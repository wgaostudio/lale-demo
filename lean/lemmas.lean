/-
Two lemmas from A. Smoktunowicz, "There are no graded domains with GK dimension
strictly between 2 and 3", Invent. Math. 164 (2006), 635-640, stated and proved
in Lean 4 by lale (https://github.com/wgaostudio/lale).

  genericProductSubspaceInclusion       Lemma 1
  genericProductsLinearIndependent      Lemma 2, which uses Lemma 1

A theorem named `..._stepN` is step N of the written proof. Checked with Lean
4.33.1 and Mathlib. To check it again, run `lake env lean lemmas.lean` in a
project that has Mathlib; the last lines print the axioms each lemma uses.
-/
import Mathlib

open scoped Pointwise

namespace GelfandKirillov

variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-- Dimension of the sum of the powers of `V` through degree `m`. -/
noncomputable def growth (V : {W : Submodule F A // FiniteDimensional F W}) (m : ℕ) : ℕ :=
  let S : Submodule F A := ⨆ i : Fin (m + 1), V.val ^ (i : ℕ)
  Module.finrank F S

/-- Gelfand–Kirillov dimension of `A` over `F`. -/
noncomputable def gkDim : EReal :=
  ⨆ V : {W : Submodule F A // FiniteDimensional F W},
    Filter.limsup (fun m : ℕ =>
      ((Real.log (growth F A V m : ℝ) / Real.log (m : ℝ) : ℝ) : EReal)) Filter.atTop

end GelfandKirillov

section
namespace LaleAux.genericProductSubspaceInclusion_step1
open scoped Pointwise TensorProduct

theorem powers_mul_le {F B : Type*} [Field F] [Ring B] [Algebra F B]
    (V : Submodule F B) :
    (⨆ i : ℕ, V ^ i) * (⨆ i : ℕ, V ^ i) ≤ ⨆ i : ℕ, V ^ i := by
  rw [Submodule.iSup_mul]
  refine iSup_le fun i => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun j => ?_
  rw [← pow_add]
  exact le_iSup (fun k : ℕ => V ^ k) (i + j)
end LaleAux.genericProductSubspaceInclusion_step1

namespace LaleAux.genericProductSubspaceInclusion_step1
open scoped Pointwise TensorProduct

/-- Words in the generators, taken in all degrees, span the scalar extension. -/
theorem span_all_degrees {K A F : Type*} [Field K] [Ring A] [Algebra K A] [Field F] [Algebra K F]
    {n : ℕ} (a : Fin n → A) (ha : Algebra.adjoin K (Set.range a) = ⊤)
    (V : Submodule F (F ⊗[K] A)) (hV : ∀ j, (1 : F) ⊗ₜ[K] a j ∈ V)
    (hone : (1 : F) ⊗ₜ[K] (1 : A) ∈ V) :
    (⨆ i : ℕ, V ^ i) = ⊤ := by
  have hle : V ≤ ⨆ i : ℕ, V ^ i := by
    simpa using (le_iSup (fun i : ℕ => V ^ i) 1)
  have hbase (x : A) : (1 : F) ⊗ₜ[K] x ∈ ⨆ i : ℕ, V ^ i := by
    have hx : x ∈ Algebra.adjoin K (Set.range a) := by rw [ha]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hle (hV j)
    | algebraMap r =>
      apply hle
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]
        using V.smul_mem (algebraMap K F r) hone
    | add x y _ _ hx hy =>
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have h := powers_mul_le V (Submodule.mul_mem_mul hx hy)
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using h
  apply eq_top_iff.mpr
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul f x =>
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      (⨆ i : ℕ, V ^ i).smul_mem f (hbase x)
  | add x y hx hy => exact Submodule.add_mem _ hx hy
end LaleAux.genericProductSubspaceInclusion_step1

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step1 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    (⨆ i : ℕ, D i) = ⊤ := by
  intro K A _ _ _ _ n hn a ha₁ ha F _ _ _ _ _ g _ D hD
  simp only [hD]
  refine LaleAux.genericProductSubspaceInclusion_step1.span_all_degrees a ha _ (fun j => ?_) ?_
  · exact Submodule.subset_span ⟨j, rfl⟩
  · exact Submodule.subset_span ⟨⟨0, hn⟩, by simp only [ha₁]⟩
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step2 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ m : ℕ, (⨆ i : Fin (m + 1), D (i : ℕ)) = D m := by
  intro K A _ _ _ _ n hn a ha₁ _ F _ _ _ _ _ g _ D hD m
  have hone : (1 : F ⊗[K] A) ∈ Submodule.span F
      (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j)) := by
    exact Submodule.subset_span ⟨⟨0, hn⟩, congrArg (fun x : A => (1 : F) ⊗ₜ[K] x) ha₁⟩
  have hmono : Monotone D := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hD, hD, pow_succ]
    intro x hx
    simpa only [mul_one] using Submodule.mul_mem_mul hx hone
  apply le_antisymm
  · exact iSup_le fun i => hmono (Nat.le_of_lt_succ i.isLt)
  · exact le_iSup (fun i : Fin (m + 1) => D (i : ℕ)) (Fin.last m)
end

section
namespace LaleAux.genericProductSubspaceInclusion_step3
/-- In a dependence choose a term of highest total degree, breaking ties
by largest second index. It belongs to every subspace containing all
strictly earlier terms. -/
theorem leading_term {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {k : ℕ} (v : Fin k × Fin k → M) (h : ¬ LinearIndependent F v) :
    ∃ p : Fin k × Fin k, ∀ S : Submodule F M,
      (∀ q : Fin k × Fin k, (q.1.val + q.2.val < p.1.val + p.2.val ∨
        (q.1.val + q.2.val = p.1.val + p.2.val ∧ q.2.val < p.2.val)) → v q ∈ S) →
      v p ∈ S := by
  classical
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  let s := Finset.univ.filter (fun q => c q ≠ 0)
  let degree (q : Fin k × Fin k) := toLex (q.1.val + q.2.val, q.2.val)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image s degree hs
  refine ⟨p, fun S hS => ?_⟩
  have hp' : c p ≠ 0 := (Finset.mem_filter.mp hp).2
  apply (S.smul_mem_iff hp').mp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p)] at hc
  rw [eq_neg_of_add_eq_zero_right hc] -- isolate term
  apply S.neg_mem
  apply S.sum_mem
  intro q hq
  by_cases hq' : c q = 0
  · simp [hq']
  apply S.smul_mem
  apply hS
  have hd := Prod.Lex.le_iff.mp (hmax q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩))
  change q.1.val + q.2.val < p.1.val + p.2.val ∨
    (q.1.val + q.2.val = p.1.val + p.2.val ∧ q.2.val ≤ p.2.val) at hd
  rcases hd with hlt | ⟨heq, hle⟩
  · exact Or.inl hlt
  right
  refine ⟨heq, lt_of_le_of_ne hle fun he => ?_⟩
  exact (Finset.mem_erase.mp hq).1 (Prod.ext (Fin.ext (by omega)) (Fin.ext he))
end LaleAux.genericProductSubspaceInclusion_step3

namespace LaleAux.genericProductSubspaceInclusion_step3
open scoped Pointwise

/-- Split the earlier terms into terms of smaller total degree and terms
on the same diagonal with larger first index. -/
theorem diagonal_relation {F R : Type*} [Field F] [Ring R] [Algebra F R]
    [Nontrivial R] (D : ℕ → Submodule F R) (hmono : Monotone D)
    (C B : ℕ → R) (hc : C 0 = 1) (hb : B 0 = 1)
    (hdeg : ∀ i j, C i * B j ∈ D (i + j))
    {k : ℕ} (h : ¬ LinearIndependent F (fun q : Fin k × Fin k => C q.1.val * B q.2.val)) :
    ∃ e z : ℕ, e < k ∧ z < k ∧ 0 < z + e ∧
      C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) := by
  obtain ⟨⟨⟨e, he⟩, ⟨z, hz⟩⟩, hlead⟩ := leading_term _ h
  dsimp only at hlead
  refine ⟨e, z, he, hz, ?_, ?_⟩
  · by_contra! hzero
    have hbot := hlead ⊥ (by intros q hq; omega)
    rw [show e = 0 by omega, show z = 0 by omega, hc, hb, one_mul,
      Submodule.mem_bot] at hbot
    exact one_ne_zero hbot
  apply hlead
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ hq
  dsimp only at hq ⊢
  rcases hq with hlt | ⟨heq, hjz⟩
  · exact (le_sup_right : D (z + e - 1) ≤ _)
      (hmono (show i + j ≤ z + e - 1 by omega) (hdeg i j))
  · refine (le_sup_left : (Submodule.span F (Set.range (fun r : Fin z =>
        C (e + (r.val + 1)) * B (z - (r.val + 1))))) ≤ _) ?_
    apply Submodule.subset_span
    refine ⟨⟨z - j - 1, by omega⟩, ?_⟩
    dsimp only
    rw [show e + (z - j - 1 + 1) = i by omega, show z - (z - j - 1 + 1) = j by omega]
end LaleAux.genericProductSubspaceInclusion_step3

namespace LaleAux.genericProductSubspaceInclusion_step3
open scoped Pointwise TensorProduct

theorem nontrivial_of_gk {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (h : 2 ≤ GelfandKirillov.gkDim K A) : Nontrivial A := by
  by_contra! hA
  have hle : GelfandKirillov.gkDim K A ≤ 0 := by
    apply iSup_le
    intro V
    have hg (m : ℕ) : GelfandKirillov.growth K A V m = 0 := by
      unfold GelfandKirillov.growth
      exact Module.finrank_zero_of_subsingleton
    simp [hg, Filter.limsup_const]
  have : (2 : EReal) ≤ 0 := h.trans hle
  exact (not_lt_of_ge this) (by positivity)

theorem word_mem_pow {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (V : Submodule F R) {ι : Type*} (f : ι → R) (hf : ∀ i, f i ∈ V)
    (l : List ι) : (l.map f).prod ∈ V ^ l.length := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    simp
    exact ⟨1, map_one _⟩
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Submodule.mul_mem_mul (hf i) ih

theorem generic_mem {K A F : Type*} [Field K] [Ring A] [Algebra K A]
    [Field F] [Algebra K F] {n : ℕ} (a : Fin n → A) (x : Fin n → F) :
    (∑ j, x j ⊗ₜ[K] a j) ∈ Submodule.span F (Set.range (fun j => (1 : F) ⊗ₜ[K] a j)) := by
  let V := Submodule.span F (Set.range (fun j => (1 : F) ⊗ₜ[K] a j))
  apply V.sum_mem
  intro j _
  have hj : (1 : F) ⊗ₜ[K] a j ∈ V := Submodule.subset_span ⟨j, rfl⟩
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using V.smul_mem (x j) hj
end LaleAux.genericProductSubspaceInclusion_step3

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step3 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    (∀ m : ℕ, (⨆ i : Fin (m + 1), D (i : ℕ)) = D m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∃ e z : ℕ, e < k ∧ z < k ∧
      ((0 < z ∧ B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (r.val + 1) * B (z - (r.val + 1))))) ⊔ D (z - 1)) ∨
       (0 < z + e ∧ C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1))) := by
  intro K A _ _ _ hdim n hn a _ _ F _ _ _ _ _ g hg D hD hsum k hdep C B hC hB
  haveI : Nontrivial A := LaleAux.genericProductSubspaceInclusion_step3.nontrivial_of_gk hdim
  let V := Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))
  have hmem (i : ℤ) : g i ∈ V := by
    rw [hg]
    exact LaleAux.genericProductSubspaceInclusion_step3.generic_mem a
      (fun j => algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j)))
  have hmono : Monotone D := by
    intro i j hij
    rw [← hsum j]
    exact le_iSup (fun r : Fin (j + 1) => D r.val) ⟨i, Nat.lt_succ_of_le hij⟩
  have hdeg (i j : ℕ) : C i * B j ∈ D (i + j) := by
    rw [hD, pow_add, hC, hB]
    apply Submodule.mul_mem_mul
    · simpa using LaleAux.genericProductSubspaceInclusion_step3.word_mem_pow V
        (fun t : ℤ => g (t + 1)) (fun _ => hmem _) (show List ℤ from List.range i)
    · simpa using LaleAux.genericProductSubspaceInclusion_step3.word_mem_pow V
        (fun t : ℤ => g (-(t + 1))) (fun _ => hmem _) (show List ℤ from (List.range j).reverse)
  have h : ¬ LinearIndependent F (fun q : Fin k × Fin k => C q.1.val * B q.2.val) := by
    simpa only [hC, hB] using hdep
  obtain ⟨e, z, he, hz, hrel⟩ :=
    LaleAux.genericProductSubspaceInclusion_step3.diagonal_relation D hmono C B
      (by simp [hC]) (by simp [hB]) hdeg h
  exact ⟨e, z, he, hz, Or.inr hrel⟩
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step4 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ z : ℕ, z < k → 1 ≤ z →
      (B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (r.val + 1) * B (z - (r.val + 1))))) ⊔ D (z - 1) ↔
       C 0 * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (0 + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + 0 - 1)) := by
  simp_all
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step5 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k →
    (0 < z + e ∧ C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1)) →
    z = 0 → 1 ≤ e ∧ C e ∈ D (e - 1) := by
  aesop
end

section
namespace LaleAux.genericProductSubspaceInclusion_step6
open scoped BigOperators Pointwise TensorProduct

/-- Distribute the ordered product of sums by splitting each word into its
first letter and its tail. Only the coefficients are multiplied commutatively. -/
theorem expand_words {K A F : Type*} [Field K] [Ring A] [Algebra K A]
    [Field F] [Algebra K F] {n : ℕ} (a : Fin n → A) (e : ℕ)
    (x : Fin e → Fin n → F) :
    (List.ofFn (fun i : Fin e => ∑ j, x i j ⊗ₜ[K] a j)).prod =
      ∑ w : Fin e → Fin n, (∏ i, x i (w i)) ⊗ₜ[K]
        (List.ofFn (fun i => a (w i))).prod := by
  induction e with
  | zero =>
    rw [Fintype.sum_unique]
    simp [Algebra.TensorProduct.one_def]
  | succ e ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => x i.succ),
      Finset.sum_mul, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (e + 1) => Fin n)),
      Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, Fin.prod_univ_succ,
      List.ofFn_succ, List.prod_cons, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
end LaleAux.genericProductSubspaceInclusion_step6

namespace LaleAux.genericProductSubspaceInclusion_step6
open scoped Pointwise TensorProduct

/-- Products of spans are spanned by products, including the empty product. -/
theorem span_words {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : Type*) [Field F] [Algebra K F] {n : ℕ} (a : Fin n → A) (m : ℕ) :
    (Submodule.span F (Set.range (fun j => (1 : F) ⊗ₜ[K] a j))) ^ m =
      Submodule.span F (Set.range (fun w : Fin m → Fin n =>
        (1 : F) ⊗ₜ[K] (List.ofFn (fun i => a (w i))).prod)) := by
  induction m with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span]
    simp [Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [pow_succ', ih, Submodule.span_mul_span]
    congr 1
    ext b
    rw [Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      refine ⟨Fin.cons j w, ?_⟩
      simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    · rintro ⟨w, rfl⟩
      refine ⟨_, ⟨w 0, rfl⟩, _, ⟨fun i : Fin m => w i.succ, rfl⟩, ?_⟩
      simp only [List.ofFn_succ, List.prod_cons, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end LaleAux.genericProductSubspaceInclusion_step6

namespace LaleAux.genericProductSubspaceInclusion_step6
open scoped BigOperators

/-- At a position where two words differ, kill just the variable chosen
by the first word. This separates the monomials already in the polynomial ring. -/
theorem distinct_words (K F : Type*) [Field K] [Field F] {n : ℕ}
    [Algebra (MvPolynomial (ℤ × Fin n) K) F]
    [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F] (e : ℕ) :
    Function.Injective (fun w : Fin e → Fin n =>
      ∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (MvPolynomial.X ((i.val : ℤ) + 1, w i))) := by
  intro w v h
  simp only [← map_prod] at h
  have hp := IsFractionRing.injective (MvPolynomial (ℤ × Fin n) K) F h
  funext i
  by_contra hne
  let y : ℤ × Fin n → K := fun p => if p = ((i.val : ℤ) + 1, w i) then 0 else 1
  have hy := congrArg (MvPolynomial.eval y) hp
  simp only [map_prod, MvPolynomial.eval_X] at hy
  have hw : (∏ j : Fin e, y ((j.val : ℤ) + 1, w j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [y])
  have hv : (∏ j : Fin e, y ((j.val : ℤ) + 1, v j)) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    apply if_neg
    intro heq
    have hji : j = i := by
      have he := congrArg Prod.fst heq
      dsimp only at he
      omega
    subst j
    exact hne (congrArg Prod.snd heq).symm
  exact zero_ne_one (hw.symm.trans (hy.trans hv))
end LaleAux.genericProductSubspaceInclusion_step6

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step6 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ (C : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    ∀ e : ℕ, 1 ≤ e →
    (C e = ∑ w : Fin e → Fin n,
      (∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ⊗ₜ[K]
        (List.ofFn (fun i : Fin e => a (w i))).prod) ∧
    Function.Injective (fun w : Fin e → Fin n =>
      ∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ∧
    D (e - 1) = Submodule.span F (Set.range (fun w : Fin (e - 1) → Fin n =>
      (1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (e - 1) => a (w i))).prod)) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD C hC e _
  refine ⟨?_, LaleAux.genericProductSubspaceInclusion_step6.distinct_words K F e, ?_⟩
  · rw [hC]
    have hr : ((List.range e).map (fun i => g ((i : ℤ) + 1))) =
        List.ofFn (fun i : Fin e => g ((i.val : ℤ) + 1)) := by
      apply List.ext_getElem <;> simp [← List.map_eq_flatMap]
    rw [hr]
    simp only [hg]
    exact LaleAux.genericProductSubspaceInclusion_step6.expand_words (K := K) a e
      (fun i j => algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X ((i.val : ℤ) + 1, j)))
  · rw [hD]
    exact LaleAux.genericProductSubspaceInclusion_step6.span_words (K := K) F a (e - 1)
end

section
namespace LaleAux.genericProductSubspaceInclusion_step7
open scoped BigOperators

/-- A coefficient functional on polynomials extends K-linearly to the fraction
field. Applied to the given family of distinct monomials, it selects one term. -/
theorem monomial_selector (K F : Type*) [Field K] [Field F] {σ ι τ : Type*}
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    [IsScalarTower K (MvPolynomial σ K) F] [IsFractionRing (MvPolynomial σ K) F]
    [DecidableEq ι] [Fintype τ] (x : ι → τ → σ)
    (hinj : Function.Injective (fun v : ι => ∏ i : τ,
      algebraMap (MvPolynomial σ K) F (MvPolynomial.X (x v i)))) (w : ι) :
    ∃ L : F →ₗ[K] F, ∀ v : ι, L (∏ i : τ,
      algebraMap (MvPolynomial σ K) F (MvPolynomial.X (x v i))) = if v = w then 1 else 0 := by
  classical
  let emb := (IsScalarTower.toAlgHom K (MvPolynomial σ K) F).toLinearMap
  have hemb : Function.Injective emb := IsFractionRing.injective (MvPolynomial σ K) F
  obtain ⟨r, hr⟩ := emb.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hemb)
  let d (v : ι) : σ →₀ ℕ := ∑ i : τ, Finsupp.single (x v i) 1
  have hd (v : ι) : (∏ i : τ, algebraMap (MvPolynomial σ K) F (MvPolynomial.X (x v i))) =
      emb (MvPolynomial.monomial (d v) 1) := by
    rw [← map_prod]
    unfold d
    rw [MvPolynomial.monomial_sum_one]
    rfl
  have hdi : Function.Injective d := by
    intro u v huv
    apply hinj
    exact (hd u).trans (by rw [huv, ← hd])
  refine ⟨(Algebra.linearMap K F).comp ((MvPolynomial.lcoeff K (d w)).comp r), fun v => ?_⟩
  have hret (p : MvPolynomial σ K) : r (emb p) = p := DFunLike.congr_fun hr p
  rw [hd, LinearMap.comp_apply, LinearMap.comp_apply, hret]
  change algebraMap K F (MvPolynomial.coeff (d w) (MvPolynomial.monomial (d v) (1 : K))) = _
  simp [MvPolynomial.coeff_monomial, hdi.eq_iff, apply_ite]
end LaleAux.genericProductSubspaceInclusion_step7

namespace LaleAux.genericProductSubspaceInclusion_step7
open scoped BigOperators TensorProduct

/-- Applying a K-linear map on the scalar factor preserves every F-span
of constant tensors. A functional selecting one coefficient thus recovers
the corresponding constant tensor in the same span. -/
theorem compare_coefficients {K F A ι κ : Type*} [Field K] [Field F] [Algebra K F]
    [AddCommGroup A] [Module K A] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (m : ι → F) (a : ι → A) (b : κ → A)
    (h : (∑ i, m i ⊗ₜ[K] a i) ∈ Submodule.span F (Set.range (fun j => (1 : F) ⊗ₜ[K] b j)))
    (w : ι) (hs : ∃ L : F →ₗ[K] F, ∀ i, L (m i) = if i = w then 1 else 0) :
    (1 : F) ⊗ₜ[K] a w ∈ Submodule.span F (Set.range (fun j => (1 : F) ⊗ₜ[K] b j)) := by
  obtain ⟨L, hL⟩ := hs
  rw [Submodule.mem_span_range_iff_exists_fun] at h ⊢
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => L (c j), ?_⟩
  have he := congrArg (TensorProduct.map L (LinearMap.id (R := K) (M := A))) hc
  simp only [map_sum, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    TensorProduct.map_tmul, LinearMap.id_apply, hL] at he ⊢
  simpa [TensorProduct.ite_tmul] using he
end LaleAux.genericProductSubspaceInclusion_step7

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step7 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ (C : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    ∀ e : ℕ, (1 ≤ e ∧ C e ∈ D (e - 1)) →
    ((C e = ∑ w : Fin e → Fin n,
      (∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ⊗ₜ[K]
        (List.ofFn (fun i : Fin e => a (w i))).prod) ∧
     Function.Injective (fun w : Fin e → Fin n =>
       ∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
         (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ∧
     D (e - 1) = Submodule.span F (Set.range (fun w : Fin (e - 1) → Fin n =>
       (1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (e - 1) => a (w i))).prod))) →
    (∀ w : Fin e → Fin n,
      ((1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin e => a (w i))).prod) ∈ D (e - 1)) ∧
    D e = D (e - 1) := by
  intro K A _ _ _ hdim n hn a ha₁ ha F _ _ _ _ _ g hg D hD C _ e he hexp
  obtain ⟨_, hmem⟩ := he
  obtain ⟨hC, hinj, hspan⟩ := hexp
  rw [hC, hspan] at hmem
  have hw : ∀ w : Fin e → Fin n,
      (1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin e => a (w i))).prod ∈ D (e - 1) := by
    intro w
    rw [hspan]
    exact LaleAux.genericProductSubspaceInclusion_step7.compare_coefficients _ _ _ hmem w
      (LaleAux.genericProductSubspaceInclusion_step7.monomial_selector K F
        (fun (v : Fin e → Fin n) (i : Fin e) => ((i.val : ℤ) + 1, v i)) hinj w)
  refine ⟨hw, le_antisymm ?_ ?_⟩
  · rw [hD e, LaleAux.genericProductSubspaceInclusion_step6.span_words (K := K) F a e]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact hw w
  · rw [← genericProductSubspaceInclusion_step2 K A hdim n hn a ha₁ ha F g hg D hD e]
    exact le_iSup (fun i : Fin (e + 1) => D i.val) ⟨e - 1, by omega⟩
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step8 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e : ℕ, e < k → 1 ≤ e → D e = D (e - 1) →
    B e ∈ D e ∧ B e ∈ D (e - 1) ∧
    (0 < e ∧ B e ∈ (Submodule.span F (Set.range (fun r : Fin e =>
      C (r.val + 1) * B (e - (r.val + 1))))) ⊔ D (e - 1)) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD k _ C B _ hB e _ he hEq
  let V := Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))
  have hmem (i : ℤ) : g i ∈ V := by
    rw [hg]
    exact LaleAux.genericProductSubspaceInclusion_step3.generic_mem a
      (fun j => algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j)))
  have hBe : B e ∈ D e := by
    rw [hB, hD]
    simpa using LaleAux.genericProductSubspaceInclusion_step3.word_mem_pow V
      (fun t : ℤ => g (-(t + 1))) (fun _ => hmem _) (show List ℤ from (List.range e).reverse)
  have hprev : B e ∈ D (e - 1) := hEq ▸ hBe
  exact ⟨hBe, hprev, he, (le_sup_right : D (e - 1) ≤ _) hprev⟩
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step9 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    (∃ e z : ℕ, e < k ∧ z < k ∧
      ((0 < z ∧ B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (r.val + 1) * B (z - (r.val + 1))))) ⊔ D (z - 1)) ∨
       (0 < z + e ∧ C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1)))) →
    (∀ z : ℕ, z < k → 1 ≤ z →
      (B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (r.val + 1) * B (z - (r.val + 1))))) ⊔ D (z - 1) ↔
       C 0 * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
          C (0 + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + 0 - 1))) →
    (∀ e z : ℕ, e < k → z < k →
      (0 < z + e ∧ C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
        C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1)) →
      z = 0 → 1 ≤ e ∧ C e ∈ D (e - 1)) →
    (∀ e : ℕ, 1 ≤ e →
      (C e = ∑ w : Fin e → Fin n,
        (∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
          (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ⊗ₜ[K]
          (List.ofFn (fun i : Fin e => a (w i))).prod) ∧
      Function.Injective (fun w : Fin e → Fin n =>
        ∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
          (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ∧
      D (e - 1) = Submodule.span F (Set.range (fun w : Fin (e - 1) → Fin n =>
        (1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (e - 1) => a (w i))).prod))) →
    (∀ e : ℕ, (1 ≤ e ∧ C e ∈ D (e - 1)) →
      ((C e = ∑ w : Fin e → Fin n,
        (∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
          (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ⊗ₜ[K]
          (List.ofFn (fun i : Fin e => a (w i))).prod) ∧
       Function.Injective (fun w : Fin e → Fin n =>
         ∏ i : Fin e, algebraMap (MvPolynomial (ℤ × Fin n) K) F
           (MvPolynomial.X ((i.val : ℤ) + 1, w i))) ∧
       D (e - 1) = Submodule.span F (Set.range (fun w : Fin (e - 1) → Fin n =>
         (1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (e - 1) => a (w i))).prod))) →
      (∀ w : Fin e → Fin n,
        ((1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin e => a (w i))).prod) ∈ D (e - 1)) ∧
      D e = D (e - 1)) →
    (∀ e : ℕ, e < k → 1 ≤ e → D e = D (e - 1) →
      B e ∈ D e ∧ B e ∈ D (e - 1) ∧
      (0 < e ∧ B e ∈ (Submodule.span F (Set.range (fun r : Fin e =>
        C (r.val + 1) * B (e - (r.val + 1))))) ⊔ D (e - 1))) →
    ∃ e z : ℕ, e < k ∧ 1 ≤ z ∧ z < k ∧
      C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
        C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D _ k _ C B _ _ h3 h4 h5 h6 h7 h8
  obtain ⟨e, z, he, hz, hrel⟩ := h3
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le e) he
  rcases hrel with ⟨hzpos, hB⟩ | hCB
  · exact ⟨0, z, hk, hzpos, hz, (h4 z hz hzpos).mp hB⟩
  · by_cases hz0 : z = 0
    · have hC := h5 e z he hz hCB hz0
      have hEq := (h7 e hC (h6 e hC.1)).2
      obtain ⟨_, _, hepos, hB⟩ := h8 e he hC.1 hEq
      exact ⟨0, e, hk, hepos, he, (h4 e he hepos).mp hB⟩
    · exact ⟨e, z, he, Nat.pos_of_ne_zero hz0, hz, hCB.2⟩
end

section
namespace LaleAux.genericProductSubspaceInclusion_step10
section
variable {ι K F : Type*} [Field K] [Field F] [Algebra K F]
  [Algebra (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) F]
  [IsFractionRing (MvPolynomial ι K) F]

/-- The polynomial variables remain independent in the field of fractions. -/
theorem variables_independent (x : ι → F)
    (hx : ∀ i, x i = algebraMap (MvPolynomial ι K) F (MvPolynomial.X i)) :
    AlgebraicIndependent K x := by
  rw [funext hx]
  exact (MvPolynomial.algebraicIndependent_X ι K).map
    (f := IsScalarTower.toAlgHom K (MvPolynomial ι K) F)
    (IsFractionRing.injective (MvPolynomial ι K) F).injOn

/-- Every fraction belongs to the field generated by all variables. -/
theorem variables_generate (x : ι → F)
    (hx : ∀ i, x i = algebraMap (MvPolynomial ι K) F (MvPolynomial.X i)) :
    IntermediateField.adjoin K (Set.range x) = ⊤ := by
  let S := IntermediateField.adjoin K (Set.range x)
  have hpoly (p : MvPolynomial ι K) : algebraMap (MvPolynomial ι K) F p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (MvPolynomial ι K) F]
      exact S.algebraMap_mem r
    | add p q hp hq =>
      rw [map_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, ← hx i]
      exact S.mul_mem hp (IntermediateField.subset_adjoin K _ (Set.mem_range_self i))
  apply eq_top_iff.mpr
  intro r _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι K) r
  exact S.div_mem (hpoly p) (hpoly q)
end

section
variable {ι K F : Type*} [Field K] [Field F] [Algebra K F]

theorem split_independent {x : ι → F} (h : AlgebraicIndependent K x) (Y : Set ι) :
    AlgebraicIndependent K (fun t : ↥(Yᶜ : Set ι) => x t.val) ∧
    AlgebraicIndependent (↥(IntermediateField.adjoin K (x '' Yᶜ))) (fun t : ↥Y => x t.val) := by
  rw [IntermediateField.algebraicIndependent_adjoin_iff]
  exact (AlgebraicIndependent.iff_adjoin_image_compl Y).mp h

theorem split_generate {x : ι → F} (h : IntermediateField.adjoin K (Set.range x) = ⊤)
    (Y : Set ι) :
    IntermediateField.adjoin (↥(IntermediateField.adjoin K (x '' Yᶜ))) (x '' Y) = ⊤ := by
  apply (IntermediateField.restrictScalars_eq_top_iff (K := K)).mp
  rw [IntermediateField.adjoin_adjoin_left, ← Set.image_union, Set.compl_union_self, Set.image_univ]
  exact h
end
end LaleAux.genericProductSubspaceInclusion_step10

namespace LaleAux.genericProductSubspaceInclusion_step10
open scoped TensorProduct

/-- Extending scalars in two stages gives the same tensor product. -/
theorem extend_in_stages {K F : Type*} [Field K] [Field F] [Algebra K F]
    (L : IntermediateField K F) (A : Type*) [Ring A] [Algebra K A] :
    ∃ T : (F ⊗[↥L] (↥L ⊗[K] A)) ≃ₗ[F] (F ⊗[K] A),
      ∀ (r : F) (c : ↥L) (b : A),
        T (r ⊗ₜ[↥L] (c ⊗ₜ[K] b)) = (r * (c : F)) ⊗ₜ[K] b := by
  refine ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange K L F F A, ?_⟩
  intro r c b
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_comm]
  rfl
end LaleAux.genericProductSubspaceInclusion_step10

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step10 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z + e →
    C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) →
    ∀ x : (ℤ × Fin n) → F,
    (∀ t, x t = algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X t)) →
    ∃ Y : Set (ℤ × Fin n), Y = {t | -(z : ℤ) < t.1 ∧ t.1 < 0} ∧
      ∃ L : IntermediateField K F,
        L = IntermediateField.adjoin K (x '' Yᶜ) ∧
        AlgebraicIndependent K (fun t : ↥(Yᶜ : Set (ℤ × Fin n)) => x t.val) ∧
        AlgebraicIndependent (↥L) (fun t : ↥Y => x t.val) ∧
        IntermediateField.adjoin (↥L) (x '' Y) = ⊤ ∧
        ∃ T : (F ⊗[↥L] (↥L ⊗[K] A)) ≃ₗ[F] (F ⊗[K] A),
          ∀ (r : F) (c : ↥L) (b : A),
            T (r ⊗ₜ[↥L] (c ⊗ₜ[K] b)) = (r * (c : F)) ⊗ₜ[K] b := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D _ k _ C B _ _ e z _ _ _ _ x hx
  let Y : Set (ℤ × Fin n) := {t | -(z : ℤ) < t.1 ∧ t.1 < 0}
  let L := IntermediateField.adjoin K (x '' Yᶜ)
  have hi := LaleAux.genericProductSubspaceInclusion_step10.variables_independent (K := K) x hx
  have hg := LaleAux.genericProductSubspaceInclusion_step10.variables_generate (K := K) x hx
  obtain ⟨hcomp, hY⟩ := LaleAux.genericProductSubspaceInclusion_step10.split_independent hi Y
  exact ⟨Y, rfl, L, rfl, hcomp, hY,
    LaleAux.genericProductSubspaceInclusion_step10.split_generate hg Y,
    LaleAux.genericProductSubspaceInclusion_step10.extend_in_stages L A⟩
end

section
namespace LaleAux.genericProductSubspaceInclusion_step11
open scoped Pointwise

section
open Submodule

variable {L F R S : Type*} [Field L] [Field F] [Algebra L F]
  [Ring R] [Ring S] [Algebra L R] [Algebra L S] [Algebra F S] [IsScalarTower L F S]

/-- Multiplying a subspace on the left only requires multiplying its generators. -/
theorem span_left_mul (F : Type*) [Field F] [Algebra F S] (b : S) (s : Set S) :
    span F ((fun d => b * d) '' (span F s : Set S)) = span F ({b} * s) := by
  rw [Set.singleton_mul]
  change span F (LinearMap.mulLeft F b '' (span F s : Set S)) =
    span F (LinearMap.mulLeft F b '' s)
  rw [span_image, span_eq, map_span]

/-- Taking the L-span of a set of lifts does not change their F-span. -/
theorem span_lifts (φ : R →ₐ[L] S) (s : Set R) :
    span F (φ '' (span L s : Set R)) = span F (φ '' s) := by
  change span F (↑((span L s).map φ.toLinearMap) : Set S) = _
  rw [map_span, span_span_of_tower]
  rfl

/-- A sum of two spaces of words, the first with a fixed left factor,
    descends if the letters and the factor have lifts. -/
theorem words_descend (φ : R →ₐ[L] S) (s : Set R) (p : R) (m n : ℕ) :
    ∃ W : Submodule L R,
      (span F ((fun d => φ p * d) '' ((span F (φ '' s)) ^ m : Submodule F S)) ⊔
       (span F (φ '' s)) ^ n) = span F (φ '' (W : Set R)) := by
  refine ⟨span L ({p} * s ^ m ∪ s ^ n), ?_⟩
  rw [span_lifts, Set.image_union, Set.image_mul, Set.image_singleton,
    Set.image_pow, Set.image_pow, span_union, span_pow, span_pow, span_left_mul]

end
end LaleAux.genericProductSubspaceInclusion_step11

namespace LaleAux.genericProductSubspaceInclusion_step11
open scoped Pointwise TensorProduct

section
variable {K F A : Type*} [Field K] [Field F] [Algebra K F] [Ring A] [Algebra K A]

/-- The restriction of the given scalar extension equivalence to elements
    over L is the algebra map extending the inclusion L → F. -/
theorem extension_on_one (L : IntermediateField K F)
    (T : (F ⊗[↥L] (↥L ⊗[K] A)) ≃ₗ[F] (F ⊗[K] A))
    (hT : ∀ (r : F) (c : ↥L) (b : A),
      T (r ⊗ₜ[↥L] (c ⊗ₜ[K] b)) = (r * (c : F)) ⊗ₜ[K] b) :
    (fun w : ↥L ⊗[K] A => T ((1 : F) ⊗ₜ[↥L] w)) =
      ⇑(Algebra.TensorProduct.map (Algebra.ofId (↥L) F) (AlgHom.id K A)) := by
  funext w
  induction w using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, LinearEquiv.map_zero, map_zero]
  | tmul c b => rw [hT, one_mul]; rfl
  | add u v hu hv => rw [TensorProduct.tmul_add, LinearEquiv.map_add, hu, hv, map_add]

end
end LaleAux.genericProductSubspaceInclusion_step11

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step11 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z + e →
    C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) →
    ∀ x : (ℤ × Fin n) → F,
    (∀ t, x t = algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X t)) →
    ∀ Y : Set (ℤ × Fin n), Y = {t | -(z : ℤ) < t.1 ∧ t.1 < 0} →
    ∀ L : IntermediateField K F,
    L = IntermediateField.adjoin K (x '' Yᶜ) →
    AlgebraicIndependent K (fun t : ↥(Yᶜ : Set (ℤ × Fin n)) => x t.val) →
    AlgebraicIndependent (↥L) (fun t : ↥Y => x t.val) →
    IntermediateField.adjoin (↥L) (x '' Y) = ⊤ →
    ∀ T : (F ⊗[↥L] (↥L ⊗[K] A)) ≃ₗ[F] (F ⊗[K] A),
    (∀ (r : F) (c : ↥L) (b : A),
      T (r ⊗ₜ[↥L] (c ⊗ₜ[K] b)) = (r * (c : F)) ⊗ₜ[K] b) →
    ∃ WL : Submodule (↥L) (↥L ⊗[K] A),
      (Submodule.span F ((fun d : F ⊗[K] A => C e * g ((e : ℤ) + 1) * d) ''
        (D (z - 1) : Set (F ⊗[K] A))) ⊔ D (z + e - 1)) =
      Submodule.span F ((fun w : ↥L ⊗[K] A => T ((1 : F) ⊗ₜ[↥L] w)) ''
        (WL : Set (↥L ⊗[K] A))) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD k _ C B hC _ e z _ _ _ _ x hx Y hY L hL _ _ _ T hT
  let φ : (↥L ⊗[K] A) →ₐ[↥L] (F ⊗[K] A) :=
    Algebra.TensorProduct.map (Algebra.ofId (↥L) F) (AlgHom.id K A)
  have hφ : (fun w : ↥L ⊗[K] A => T ((1 : F) ⊗ₜ[↥L] w)) = ⇑φ :=
    LaleAux.genericProductSubspaceInclusion_step11.extension_on_one L T hT
  have hpos (i : ℕ) : g ((i : ℤ) + 1) ∈ φ.range := by
    rw [hg]
    apply φ.range.sum_mem
    intro j _
    rw [← hx]
    have hmem : x ((i : ℤ) + 1, j) ∈ L := by
      rw [hL]
      apply IntermediateField.subset_adjoin
      refine ⟨_, ?_, rfl⟩
      rw [hY]
      exact fun h => (not_lt_of_ge (by positivity : (0 : ℤ) ≤ (i : ℤ) + 1)) h.2
    exact ⟨(⟨_, hmem⟩ : ↥L) ⊗ₜ[K] a j, rfl⟩
  have hCe : C e ∈ φ.range := by
    rw [hC]
    apply φ.range.list_prod_mem
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_pure] at hi
    obtain ⟨j, _, rfl⟩ := hi
    exact hpos j
  obtain ⟨p, hp⟩ := φ.range.mul_mem hCe (hpos e)
  let s := Set.range (fun j : Fin n => (1 : ↥L) ⊗ₜ[K] a j)
  have hs : Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j) = φ '' s := by
    unfold s
    rw [← Set.range_comp]
    rfl
  rw [hφ, hD, hD, hs, ← hp]
  exact LaleAux.genericProductSubspaceInclusion_step11.words_descend (F := F) φ s p (z - 1) (z + e - 1)
end

section
namespace LaleAux.genericProductSubspaceInclusion_step12
/-- Split the ordered product immediately after the factor of index `e+1`. -/
theorem split_prefix {R : Type*} [Monoid R] (g : ℤ → R) (e m : ℕ) :
    ((List.range (e + (m + 1))).map (fun i => g ((i : ℤ) + 1))).prod =
    ((List.range (e + 1)).map (fun i => g ((i : ℤ) + 1))).prod *
    ((List.range m).map (fun i => g ((e : ℤ) + (i : ℤ) + 2))).prod := by
  have hcast (l : List ℕ) : (show List ℤ from l) = l.map (fun i : ℕ => (i : ℤ)) :=
    (map_eq_bind_pure_comp List (fun i : ℕ => (i : ℤ)) l).symm
  rw [show e + (m + 1) = (e + 1) + m by omega, List.range_add]
  simp only [hcast, List.map_append, List.map_map, List.prod_append, Function.comp_def]
  have hidx (i : ℕ) : ((↑(e + 1 + i) : ℤ) + 1) = (e : ℤ) + i + 2 := by omega
  simp only [hidx]
end LaleAux.genericProductSubspaceInclusion_step12

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step12 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z + e →
    C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) →
    (∀ r : Fin z,
      ((List.range r.val).map (fun i => g ((e : ℤ) + (i : ℤ) + 2))).prod *
        B (z - (r.val + 1)) ∈ D (z - 1)) ∧
    ((Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) ≤
      (Submodule.span F {C (e + 1)} * D (z - 1)) ⊔ D (z + e - 1)) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD k _ C B hC hB e z _ _ _ _
  let V := Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))
  have hmem (i : ℤ) : g i ∈ V := by
    rw [hg]
    exact LaleAux.genericProductSubspaceInclusion_step3.generic_mem a
      (fun j => algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j)))
  have htail (r : Fin z) :
      ((List.range r.val).map (fun i => g ((e : ℤ) + (i : ℤ) + 2))).prod *
        B (z - (r.val + 1)) ∈ D (z - 1) := by
    rw [hD, show z - 1 = r.val + (z - (r.val + 1)) by omega, pow_add, hB]
    apply Submodule.mul_mem_mul
    · simpa using LaleAux.genericProductSubspaceInclusion_step3.word_mem_pow V
        (fun t : ℤ => g ((e : ℤ) + t + 2)) (fun _ => hmem _)
        (show List ℤ from List.range r.val)
    · simpa using LaleAux.genericProductSubspaceInclusion_step3.word_mem_pow V
        (fun t : ℤ => g (-(t + 1))) (fun _ => hmem _)
        (show List ℤ from (List.range (z - (r.val + 1))).reverse)
  refine ⟨htail, sup_le_sup (Submodule.span_le.mpr ?_) le_rfl⟩
  rintro _ ⟨r, rfl⟩
  dsimp only
  rw [hC (e + (r.val + 1)), LaleAux.genericProductSubspaceInclusion_step12.split_prefix g e r.val,
    ← hC (e + 1), mul_assoc]
  exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton _)) (htail r)
end

section
namespace LaleAux.genericProductSubspaceInclusion_step13
open scoped BigOperators TensorProduct

/-- In the reverse product the choice at index 0 enters on the right. -/
theorem expand_reverse {K A F : Type*} [Field K] [Ring A] [Algebra K A]
    [Field F] [Algebra K F] {n : ℕ} (a : Fin n → A)
    {m : ℕ} (x : Fin m → Fin n → F) :
    (List.ofFn (fun i : Fin m => ∑ j : Fin n, (x i j) ⊗ₜ[K] (a j))).reverse.prod =
      ∑ w : Fin m → Fin n, (∏ i, x i (w i)) ⊗ₜ[K]
        (List.ofFn (fun i => a (w i))).reverse.prod := by
  induction m with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      ih (fun i => x i.succ),
      ← (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)).sum_comp,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Fin.prod_univ_succ, List.ofFn_succ,
      List.reverse_cons, List.prod_append, List.prod_singleton]
    simp [Fin.consEquiv, mul_comm (x 0 j)]

/-- Index the factors by `Fin m` instead of the reversed list of natural indices. -/
theorem reverse_range {R : Type*} (g : ℤ → R) (m : ℕ) :
    (List.range m).reverse.map (fun i => g (-((i : ℤ) + 1))) =
    (List.ofFn (fun i : Fin m => g (-((i.val : ℤ) + 1)))).reverse := by
  have hcast (l : List ℕ) : (show List ℤ from l) = l.map (fun i : ℕ => (i : ℤ)) :=
    (map_eq_bind_pure_comp List (fun i : ℕ => (i : ℤ)) l).symm
  simp only [hcast, List.map_map, List.map_reverse, Function.comp_def]
  congr 1
  apply List.ext_getElem <;> simp
end LaleAux.genericProductSubspaceInclusion_step13

namespace LaleAux.genericProductSubspaceInclusion_step13
open scoped BigOperators

/-- A variable occurring at a given position is unique to that row. Setting it
    to zero and all other variables to one detects the letter at that position. -/
theorem word_monomial_injective (K : Type*) [Field K] (n m : ℕ) :
    Function.Injective (fun w : Fin m → Fin n =>
      ∏ i : Fin m,
        (MvPolynomial.X (-((i.val : ℤ) + 1), w i) : MvPolynomial (ℤ × Fin n) K)) := by
  intro w v h
  funext i
  by_contra hne
  let p : ℤ × Fin n := (-((i.val : ℤ) + 1), w i)
  let f : ℤ × Fin n → K := fun q => if q = p then 0 else 1
  have he := congrArg (MvPolynomial.eval f) h
  simp only [map_prod, MvPolynomial.eval_X] at he
  have hw : (∏ j : Fin m, f (-((j.val : ℤ) + 1), w j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f, p]
  have hv : (∏ j : Fin m, f (-((j.val : ℤ) + 1), v j)) = 1 := by
    refine Finset.prod_eq_one fun j _ => if_neg ?_
    intro hj
    have hrow : -((j.val : ℤ) + 1) = -((i.val : ℤ) + 1) := congrArg Prod.fst hj
    have hji : j = i := Fin.ext (by omega)
    subst j
    exact hne (congrArg Prod.snd hj).symm
  exact zero_ne_one (hw.symm.trans (he.trans hv))
end LaleAux.genericProductSubspaceInclusion_step13

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step13 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (B : ℕ → F ⊗[K] A),
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ z : ℕ,
    (B (z - 1) = ∑ w : Fin (z - 1) → Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) ⊗ₜ[K]
        (List.ofFn (fun i : Fin (z - 1) => a (w i))).reverse.prod) ∧
    Function.Injective (fun w : Fin (z - 1) → Fin n =>
      ∏ i : Fin (z - 1),
        (MvPolynomial.X (-((i.val : ℤ) + 1), w i) : MvPolynomial (ℤ × Fin n) K)) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D _ k _ B hB z
  refine ⟨?_, LaleAux.genericProductSubspaceInclusion_step13.word_monomial_injective K n (z - 1)⟩
  rw [hB, LaleAux.genericProductSubspaceInclusion_step13.reverse_range]
  simp only [hg, map_prod]
  exact LaleAux.genericProductSubspaceInclusion_step13.expand_reverse (K := K) a
    (fun (i : Fin (z - 1)) j => algebraMap (MvPolynomial (ℤ × Fin n) K) F
      (MvPolynomial.X (-((i.val : ℤ) + 1), j)))
end

section
namespace LaleAux.genericProductSubspaceInclusion_step14
/-- Coercing the list of indices to integers casts each entry. -/
theorem cast_range_list (l : List ℕ) : (show List ℤ from l) = l.map (fun i : ℕ => (i : ℤ)) :=
  (map_eq_bind_pure_comp List (fun i : ℕ => (i : ℤ)) l).symm

/-- The leftmost factor of the negative-indexed product is `d_z`. -/
theorem split_negative {R : Type*} [Monoid R] (g : ℤ → R) (B : ℕ → R)
    (hB : ∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)
    (z : ℕ) (hz : 0 < z) : B z = g (-(z : ℤ)) * B (z - 1) := by
  cases z with
  | zero => omega
  | succ m =>
    rw [Nat.succ_sub_one, hB, hB, List.range_succ]
    simp only [cast_range_list, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, Int.natCast_succ]

/-- Every factor of `C e` has positive row index. -/
theorem positive_prod_mem {K R : Type*} [Field K] [Ring R] [Algebra K R]
    (S : Subalgebra K R) (g : ℤ → R) (hg : ∀ t, 0 < t → g t ∈ S) (e : ℕ) :
    ((List.range e).map (fun i => g ((i : ℤ) + 1))).prod ∈ S := by
  simp only [cast_range_list, List.map_map]
  apply S.list_prod_mem
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact hg ((i : ℤ) + 1) (by omega)
end LaleAux.genericProductSubspaceInclusion_step14

namespace LaleAux.genericProductSubspaceInclusion_step14
open scoped BigOperators TensorProduct

variable {K A F : Type*} [Field K] [Ring A] [Algebra K A] [Field F] [Algebra K F]

/-- A generic factor whose coefficients lie in `L` lifts to `L ⊗[K] A`. -/
theorem factor_mem (L : IntermediateField K F) {n : ℕ} (a : Fin n → A)
    (x : Fin n → F) (hx : ∀ j, x j ∈ L) :
    (∑ j, x j ⊗ₜ[K] a j) ∈ (Algebra.TensorProduct.map L.toSubalgebra.val (AlgHom.id K A)).range := by
  apply Subalgebra.sum_mem
  intro j _
  exact ⟨(⟨x j, hx j⟩ : L) ⊗ₜ[K] a j, rfl⟩

/-- Multiply a word expansion by a prefix defined over `L`, lifting each new word
coefficient to the smaller tensor product. -/
theorem lift_expansion (L : IntermediateField K F) {ι : Type*} [Fintype ι]
    (m : ι → F) (a : ι → A) (P : F ⊗[K] A)
    (hP : P ∈ (Algebra.TensorProduct.map L.toSubalgebra.val (AlgHom.id K A)).range) :
    ∃ v : ι → L ⊗[K] A,
      (∀ w, TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w) =
        P * ((1 : F) ⊗ₜ[K] a w)) ∧
      P * (∑ w, m w ⊗ₜ[K] a w) = ∑ w, m w •
        (TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w)) := by
  let φ := Algebra.TensorProduct.map L.toSubalgebra.val (AlgHom.id K A)
  obtain ⟨p, hp⟩ := hP
  let v (w : ι) := p * ((1 : L) ⊗ₜ[K] a w)
  have hv (w : ι) : φ (v w) = P * ((1 : F) ⊗ₜ[K] a w) := by
    change φ p = P at hp
    unfold v
    rw [map_mul, hp]
    rfl
  refine ⟨v, hv, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  change P * (m w ⊗ₜ[K] a w) = m w • φ (v w)
  rw [hv, ← mul_smul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end LaleAux.genericProductSubspaceInclusion_step14

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step14 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) →
    (B (z - 1) = ∑ w : Fin (z - 1) → Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) ⊗ₜ[K]
        (List.ofFn (fun i : Fin (z - 1) => a (w i))).reverse.prod) →
    ∀ L : IntermediateField K F,
    (∀ (t : ℤ) (j : Fin n), (∀ i : Fin (z - 1), t ≠ -((i.val : ℤ) + 1)) →
      algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (t, j)) ∈ L) →
    ∃ v : (Fin (z - 1) → Fin n) → L ⊗[K] A,
      (∀ w, TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w) =
        C e * g (-(z : ℤ)) *
          ((1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (z - 1) => a (w i))).reverse.prod)) ∧
      C e * B z = ∑ w : Fin (z - 1) → Fin n,
        (algebraMap (MvPolynomial (ℤ × Fin n) K) F
          (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) •
        (TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w)) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D _ k _ C B hC hB e z _ _ hz _ hexp L hL
  let S := (Algebra.TensorProduct.map L.toSubalgebra.val (AlgHom.id K A)).range
  have hrow (t : ℤ) (ht : ∀ i : Fin (z - 1), t ≠ -((i.val : ℤ) + 1)) : g t ∈ S := by
    rw [hg]
    exact LaleAux.genericProductSubspaceInclusion_step14.factor_mem L a
      (fun j => algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (t, j)))
      (fun j => hL t j ht)
  have hc : C e ∈ S := by
    rw [hC]
    exact LaleAux.genericProductSubspaceInclusion_step14.positive_prod_mem S g
      (fun t ht => hrow t (by intro i; omega)) e
  have hd : g (-(z : ℤ)) ∈ S := hrow _ (by intro i; omega)
  rw [LaleAux.genericProductSubspaceInclusion_step14.split_negative g B hB z hz,
    ← mul_assoc (C e) (g (-(z : ℤ))) (B (z - 1)), hexp]
  exact LaleAux.genericProductSubspaceInclusion_step14.lift_expansion L
    (fun w : Fin (z - 1) → Fin n => algebraMap (MvPolynomial (ℤ × Fin n) K) F
      (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i)))
    (fun w => (List.ofFn (fun i => a (w i))).reverse.prod)
    (C e * g (-(z : ℤ))) (S.mul_mem hc hd)
end

section
namespace LaleAux.genericProductSubspaceInclusion_step15
open scoped BigOperators TensorProduct Pointwise

/-- The scalar-extended quotient map kills the span of the lifted subspace. -/
theorem quotient_relation {L F M N ι : Type*} [Field L] [Field F] [Algebra L F]
    [AddCommGroup M] [Module L M] [AddCommGroup N] [Module F N] [Fintype ι]
    (T : (F ⊗[L] M) ≃ₗ[F] N) (W : Submodule L M) (m : ι → F) (v : ι → M)
    (h : (∑ i, m i • T ((1 : F) ⊗ₜ[L] v i)) ∈
      Submodule.span F ((fun t : M => T ((1 : F) ⊗ₜ[L] t)) '' (W : Set M))) :
    (∑ i, m i ⊗ₜ[L] W.mkQ (v i)) = (0 : F ⊗[L] (M ⧸ W)) := by
  let q := (W.mkQ.baseChange F).comp T.symm.toLinearMap
  have hq (t : M) : q (T ((1 : F) ⊗ₜ[L] t)) = (1 : F) ⊗ₜ[L] W.mkQ t := by
    simp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.baseChange_tmul]
  have hle : Submodule.span F ((fun t : M => T ((1 : F) ⊗ₜ[L] t)) '' (W : Set M)) ≤
      LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hq, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero W).mpr ht, TensorProduct.tmul_zero]
  have hzero := LinearMap.mem_ker.mp (hle h)
  simpa only [map_sum, map_smul, hq, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hzero

/-- Express left multiplication by a fixed element as a submodule product. -/
theorem span_left_image {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (x : R) (D : Submodule F R) :
    Submodule.span F ((fun d => x * d) '' (D : Set R)) = Submodule.span F {x} * D := by
  rw [← Set.singleton_mul, ← Submodule.span_mul_span, Submodule.span_eq]

/-- Append the next positive-indexed factor. -/
theorem prefix_succ {R : Type*} [Monoid R] (g : ℤ → R) (C : ℕ → R)
    (hC : ∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) (e : ℕ) :
    C (e + 1) = C e * g ((e : ℤ) + 1) := by
  rw [hC, hC, List.range_succ]
  simp only [LaleAux.genericProductSubspaceInclusion_step14.cast_range_list,
    List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
end LaleAux.genericProductSubspaceInclusion_step15

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step15 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) →
    ((Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) ≤
      (Submodule.span F {C (e + 1)} * D (z - 1)) ⊔ D (z + e - 1)) →
    ∀ L : IntermediateField K F,
    ∀ T : (F ⊗[↥L] (↥L ⊗[K] A)) ≃ₗ[F] (F ⊗[K] A),
    (∀ (r : F) (c : ↥L) (b : A),
      T (r ⊗ₜ[↥L] (c ⊗ₜ[K] b)) = (r * (c : F)) ⊗ₜ[K] b) →
    ∀ WL : Submodule (↥L) (↥L ⊗[K] A),
    (Submodule.span F ((fun d : F ⊗[K] A => C e * g ((e : ℤ) + 1) * d) ''
      (D (z - 1) : Set (F ⊗[K] A))) ⊔ D (z + e - 1)) =
      Submodule.span F ((fun t : ↥L ⊗[K] A => T ((1 : F) ⊗ₜ[↥L] t)) ''
        (WL : Set (↥L ⊗[K] A))) →
    ∀ v : (Fin (z - 1) → Fin n) → ↥L ⊗[K] A,
    (∀ w, TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w) =
      C e * g (-(z : ℤ)) *
        ((1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (z - 1) => a (w i))).reverse.prod)) →
    (C e * B z = ∑ w : Fin (z - 1) → Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) •
      (TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w))) →
    (∑ w : Fin (z - 1) → Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) ⊗ₜ[↥L]
      (WL.mkQ (v w))) = (0 : F ⊗[↥L] ((↥L ⊗[K] A) ⧸ WL)) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D _ k _ C B hC _ e z _ _ _ hrel hle L T hT WL hW v _ hsum
  have hmem := hle hrel
  rw [LaleAux.genericProductSubspaceInclusion_step15.span_left_image,
    ← LaleAux.genericProductSubspaceInclusion_step15.prefix_succ g C hC e] at hW
  rw [hW, hsum] at hmem
  have hmap (t : ↥L ⊗[K] A) :
      TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) t =
        T ((1 : F) ⊗ₜ[↥L] t) :=
    (congrFun (LaleAux.genericProductSubspaceInclusion_step11.extension_on_one L T hT) t).symm
  simp only [hmap] at hmem
  exact LaleAux.genericProductSubspaceInclusion_step15.quotient_relation T WL
    (fun w : Fin (z - 1) → Fin n => algebraMap (MvPolynomial (ℤ × Fin n) K) F
      (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) v hmem
end

section
namespace LaleAux.genericProductSubspaceInclusion_step16
open scoped BigOperators TensorProduct

/-- Distinct products of an algebraically independent family are images of
    distinct elements of the monomial basis under injective evaluation. -/
theorem independent_products {L F σ ι α : Type*} [Field L] [Field F] [Algebra L F]
    [Fintype α] {x : σ → F} (h : AlgebraicIndependent L x) (f : ι → α → σ)
    (hinj : Function.Injective (fun i => ∏ j, x (f i j))) :
    LinearIndependent L (fun i => ∏ j, x (f i j)) := by
  let d (i : ι) : σ →₀ ℕ := ∑ j, Finsupp.single (f i j) 1
  let ev : MvPolynomial σ L →ₗ[L] F := (MvPolynomial.aeval x).toLinearMap
  have heval (i : ι) : ev (MvPolynomial.basisMonomials σ L (d i)) = ∏ j, x (f i j) := by
    rw [MvPolynomial.coe_basisMonomials]
    dsimp only [d, ev, AlgHom.toLinearMap_apply]
    rw [MvPolynomial.monomial_sum_one]
    change MvPolynomial.aeval x (∏ j, (MvPolynomial.X (f i j) : MvPolynomial σ L)) = _
    simp only [map_prod, MvPolynomial.aeval_X]
  have hd : Function.Injective d := by
    intro i k hik
    apply hinj
    dsimp only
    rw [← heval, ← heval, hik]
  have hev : Function.Injective ev := algebraicIndependent_iff_injective_aeval.mp h
  have hli := ((MvPolynomial.basisMonomials σ L).linearIndependent.comp d hd).map'
    ev (LinearMap.ker_eq_bot.mpr hev)
  simpa only [Function.comp_def, heval] using hli

/-- Test the tensor identity against each coordinate of a basis of the
    span of the vectors, extending that coordinate to the ambient space. -/
theorem tensor_coefficients_zero {L F M ι : Type*} [Field L] [Field F] [Algebra L F]
    [AddCommGroup M] [Module L M] [Fintype ι] {m : ι → F} (hm : LinearIndependent L m)
    (v : ι → M) (h : (∑ i, m i ⊗ₜ[L] v i) = (0 : F ⊗[L] M)) (w : ι) : v w = 0 := by
  let S := Submodule.span L (Set.range v)
  let u (i : ι) : S := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let b := Module.Free.chooseBasis L S
  suffices hu : u w = 0 from congrArg S.subtype hu |>.trans (map_zero _)
  apply b.ext_elem
  intro j
  obtain ⟨c, hc⟩ := (b.coord j).exists_extend
  have hsum := congrArg (TensorProduct.rid L F) (congrArg (c.lTensor F) h)
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at hsum
  have hw := Fintype.linearIndependent_iff.mp hm (fun i => c (v i)) hsum w
  rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, ← hc]
  exact hw
end LaleAux.genericProductSubspaceInclusion_step16

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step16 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C B : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    (∀ j : ℕ, B j = ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    C e * B z ∈ (Submodule.span F (Set.range (fun r : Fin z =>
      C (e + (r.val + 1)) * B (z - (r.val + 1))))) ⊔ D (z + e - 1) →
    ∀ x : (ℤ × Fin n) → F,
    (∀ t, x t = algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X t)) →
    ∀ Y : Set (ℤ × Fin n), Y = {t | -(z : ℤ) < t.1 ∧ t.1 < 0} →
    ∀ L : IntermediateField K F,
    L = IntermediateField.adjoin K (x '' Yᶜ) →
    AlgebraicIndependent (↥L) (fun t : ↥Y => x t.val) →
    Function.Injective (fun w : Fin (z - 1) → Fin n =>
      ∏ i : Fin (z - 1),
        (MvPolynomial.X (-((i.val : ℤ) + 1), w i) : MvPolynomial (ℤ × Fin n) K)) →
    ∀ T : (F ⊗[↥L] (↥L ⊗[K] A)) ≃ₗ[F] (F ⊗[K] A),
    (∀ (r : F) (c : ↥L) (b : A),
      T (r ⊗ₜ[↥L] (c ⊗ₜ[K] b)) = (r * (c : F)) ⊗ₜ[K] b) →
    ∀ WL : Submodule (↥L) (↥L ⊗[K] A),
    (Submodule.span F ((fun d : F ⊗[K] A => C e * g ((e : ℤ) + 1) * d) ''
      (D (z - 1) : Set (F ⊗[K] A))) ⊔ D (z + e - 1)) =
      Submodule.span F ((fun t : ↥L ⊗[K] A => T ((1 : F) ⊗ₜ[↥L] t)) ''
        (WL : Set (↥L ⊗[K] A))) →
    ∀ v : (Fin (z - 1) → Fin n) → ↥L ⊗[K] A,
    (∀ w, TensorProduct.map L.toSubalgebra.val.toLinearMap (LinearMap.id : A →ₗ[K] A) (v w) =
      C e * g (-(z : ℤ)) *
        ((1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (z - 1) => a (w i))).reverse.prod)) →
    (∑ w : Fin (z - 1) → Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F
        (∏ i : Fin (z - 1), MvPolynomial.X (-((i.val : ℤ) + 1), w i))) ⊗ₜ[↥L]
      (WL.mkQ (v w))) = (0 : F ⊗[↥L] ((↥L ⊗[K] A) ⧸ WL)) →
    ∀ w : Fin (z - 1) → Fin n, WL.mkQ (v w) = 0 ∧ v w ∈ WL := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D _ k _ C B _ _ e z _ _ _ _ x hx Y hY L _ hAI hinj T _ WL _ v _ hsum w
  let p (u : Fin (z - 1) → Fin n) := ∏ i : Fin (z - 1),
    (MvPolynomial.X (-((i.val : ℤ) + 1), u i) : MvPolynomial (ℤ × Fin n) K)
  let m := algebraMap (MvPolynomial (ℤ × Fin n) K) F ∘ p
  let f (u : Fin (z - 1) → Fin n) (i : Fin (z - 1)) : ↥Y :=
    ⟨(-((i.val : ℤ) + 1), u i), by
      rw [hY]
      simp only [Set.mem_ofPred_eq]
      omega⟩
  have hm : m = (fun u => ∏ i, x (f u i).val) := by
    funext u
    simp only [m, Function.comp_apply, p, map_prod, f, hx]
  have hmi : Function.Injective m :=
    (IsFractionRing.injective (MvPolynomial (ℤ × Fin n) K) F).comp hinj
  have hli : LinearIndependent (↥L) m := by
    rw [hm] at hmi ⊢
    exact LaleAux.genericProductSubspaceInclusion_step16.independent_products hAI f hmi
  have hw : WL.mkQ (v w) = 0 :=
    LaleAux.genericProductSubspaceInclusion_step16.tensor_coefficients_zero hli
      (fun u => WL.mkQ (v u)) hsum w
  exact ⟨hw, (Submodule.Quotient.mk_eq_zero WL).mp hw⟩
end

section
namespace LaleAux.genericProductSubspaceInclusion_step17
open scoped Pointwise TensorProduct

/-- Each element of the pointwise power is a word, with the zeroth letter on the right. -/
theorem exists_word {K A F : Type*} [Field K] [Ring A] [Algebra K A]
    [Field F] [Algebra K F] {n : ℕ} (a : Fin n → A) (m : ℕ)
    {x : F ⊗[K] A} (hx : x ∈ (Set.range (fun j => (1 : F) ⊗ₜ[K] a j)) ^ m) :
    ∃ w : Fin m → Fin n, (1 : F) ⊗ₜ[K] (List.ofFn (fun i => a (w i))).reverse.prod = x := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    exact ⟨Fin.elim0, by simp [hx, Algebra.TensorProduct.one_def]⟩
  | succ m ih =>
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨y, hy, _, ⟨j, rfl⟩, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := ih hy
    refine ⟨Fin.cons j w, ?_⟩
    simp [List.ofFn_succ, List.reverse_cons, List.prod_append,
      Algebra.TensorProduct.tmul_mul_tmul]
end LaleAux.genericProductSubspaceInclusion_step17

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step17 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    (∀ w : Fin (z - 1) → Fin n,
      C e * g (-(z : ℤ)) *
        ((1 : F) ⊗ₜ[K] (List.ofFn (fun i : Fin (z - 1) => a (w i))).reverse.prod) ∈
        (Submodule.span F {C (e + 1)} * D (z - 1)) ⊔ D (z + e - 1)) →
    Submodule.span F {C e * g (-(z : ℤ))} * D (z - 1) ≤
      (Submodule.span F {C (e + 1)} * D (z - 1)) ⊔ D (z + e - 1) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D hD k _ C _ e z _ _ _ hw
  nth_rw 1 [hD]
  rw [Submodule.span_pow, Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  intro y hy
  obtain ⟨p, hp, x, hx, rfl⟩ := Set.mem_mul.mp hy
  obtain rfl := Set.mem_singleton_iff.mp hp
  obtain ⟨w, rfl⟩ := LaleAux.genericProductSubspaceInclusion_step17.exists_word a (z - 1) hx
  exact hw w
end

section
namespace LaleAux.genericProductSubspaceInclusion_step18
/-- The rows `1, ..., e, -z, e+1` are distinct. Match them in order to the
rows of the given family, and extend this finite match to a permutation. -/
theorem match_rows {R : Type*} (g : ℤ → R) {e z : ℕ} (hz : 0 < z)
    (s : Fin (e + 2) → R) (hs : Function.Injective s)
    (hrow : ∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) :
    ∃ σ : Equiv.Perm ℤ,
      (∀ i : Fin e, g (σ ((i.val : ℤ) + 1)) = s ⟨i.val, by omega⟩) ∧
      g (σ (-(z : ℤ))) = s ⟨e, by omega⟩ ∧
      g (σ ((e : ℤ) + 1)) = s ⟨e+1, by omega⟩ := by
  choose t _ ht using hrow
  have htinj : Function.Injective t := by
    intro i j hij
    apply hs
    rw [ht i, ht j, hij]
  let r (i : Fin (e + 2)) : ℤ :=
    if i.val < e then (i.val : ℤ) + 1 else if i.val = e then -(z : ℤ) else (e : ℤ) + 1
  have hrinj : Function.Injective r := by
    intro i j h
    apply Fin.ext
    unfold r at h
    split_ifs at h <;> omega
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair r t hrinj htinj
  have h (i : Fin (e + 2)) : g (σ (r i)) = s i := by rw [hσ, ht]
  refine ⟨σ, fun i => ?_, ?_, ?_⟩
  · simpa [r, i.isLt] using h ⟨i.val, by omega⟩
  · simpa [r] using h ⟨e, by omega⟩
  · simpa [r] using h ⟨e+1, by omega⟩

/-- Renaming rows acts factor by factor on the ordered prefix. -/
theorem map_prefix {R : Type*} [Monoid R] (g : ℤ → R) (e : ℕ)
    (φ : R →* R) (s : Fin e → R) (h : ∀ i : Fin e, φ (g ((i.val : ℤ) + 1)) = s i) :
    φ ((List.range e).map (fun i => g ((i : ℤ) + 1))).prod = (List.ofFn s).prod := by
  simp only [map_list_prod, LaleAux.genericProductSubspaceInclusion_step14.cast_range_list]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hie : i < e := by simpa using hi'
    simpa using h ⟨i, hie⟩
end LaleAux.genericProductSubspaceInclusion_step18

namespace LaleAux.genericProductSubspaceInclusion_step18
open scoped TensorProduct

/-- A permutation of the free variables acts on the rational function field over K. -/
theorem rename_variables {ι : Type*} (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Algebra (MvPolynomial ι K) F] [IsScalarTower K (MvPolynomial ι K) F]
    [IsFractionRing (MvPolynomial ι K) F] (τ : Equiv.Perm ι) :
    ∃ ρ : F →ₐ[K] F, ∀ t : ι,
      ρ (algebraMap (MvPolynomial ι K) F (MvPolynomial.X t)) =
        algebraMap (MvPolynomial ι K) F (MvPolynomial.X (τ t)) := by
  let E := MvPolynomial.renameEquiv K τ
  let R : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv E.toRingEquiv
  have hR (p : MvPolynomial ι K) : R (algebraMap (MvPolynomial ι K) F p) =
      algebraMap (MvPolynomial ι K) F (E p) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap E.toRingEquiv p
  have hK (c : K) : R (algebraMap K F c) = algebraMap K F c := by
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial ι K) F, hR, E.commutes]
  refine ⟨{ R.toRingHom with commutes' := hK }, fun t => ?_⟩
  exact (hR _).trans (by rw [show E (MvPolynomial.X t) = MvPolynomial.X (τ t) by
    simp only [E, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]])

/-- Apply the variable renaming to the coefficient tensor factor only. -/
theorem rename_rows {K A F : Type*} [Field K] [Ring A] [Algebra K A]
    [Field F] [Algebra K F] {n : ℕ}
    [Algebra (MvPolynomial (ℤ × Fin n) K) F]
    [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
    [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F]
    (a : Fin n → A) (g : ℤ → F ⊗[K] A)
    (hg : ∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j))
    (σ : Equiv.Perm ℤ) :
    ∃ (φ : (F ⊗[K] A) →+* (F ⊗[K] A)) (ρ : F →ₐ[K] F),
      (∀ (c : F) (x : F ⊗[K] A), φ (c • x) = ρ c • φ x) ∧
      (∀ b : A, φ ((1 : F) ⊗ₜ[K] b) = (1 : F) ⊗ₜ[K] b) ∧
      ∀ i : ℤ, φ (g i) = g (σ i) := by
  obtain ⟨ρ, hρ⟩ := rename_variables K F (σ.prodCongr (Equiv.refl (Fin n)))
  let φ := (Algebra.TensorProduct.map ρ (AlgHom.id K A)).toRingHom
  have hφ (c : F) (b : A) : φ (c ⊗ₜ[K] b) = ρ c ⊗ₜ[K] b := rfl
  refine ⟨φ, ρ, ?_, ?_, ?_⟩
  · intro c x
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    exact congrArg (fun y => y * φ x) (hφ c 1)
  · intro b
    rw [hφ, map_one]
  · intro i
    rw [hg i, hg (σ i), map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφ, hρ]
    rfl
end LaleAux.genericProductSubspaceInclusion_step18

namespace LaleAux.genericProductSubspaceInclusion_step18
open scoped Pointwise
open Submodule

section
variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

/-- A semilinear endomorphism transports a containment of spans to
    the same containment on the images of their generating sets. -/
theorem rename_span_le (φ : R →+* R) (ρ : F → F)
    (hφ : ∀ (c : F) (x : R), φ (c • x) = ρ c • φ x) {S T : Set R}
    (h : span F S ≤ span F T) : span F (φ '' S) ≤ span F (φ '' T) := by
  apply span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hx' := h (subset_span hx)
  change φ x ∈ span F (φ '' T)
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [hφ]; exact smul_mem _ _ hu

/-- If the letters are fixed, renaming coefficients only changes the two prefixes. -/
theorem rename_inclusion (φ : R →+* R) (ρ : F → F)
    (hφ : ∀ (c : F) (x : R), φ (c • x) = ρ c • φ x)
    (S : Set R) (hfix : ∀ x ∈ S, φ x = x) (D : ℕ → Submodule F R)
    (hD : ∀ m, D m = (span F S) ^ m) {x y : R} {m l : ℕ}
    (h : span F {x} * D m ≤ (span F {y} * D m) ⊔ D l) :
    span F {φ x} * D m ≤ (span F {φ y} * D m) ⊔ D l := by
  have hS : φ '' S = S := Set.image_congr hfix |>.trans (Set.image_id S)
  simp only [hD, span_pow, span_mul_span, ← span_union] at h ⊢
  simpa only [Set.image_union, Set.image_mul, Set.image_singleton, Set.image_pow, hS]
    using rename_span_le φ ρ hφ h
end
end LaleAux.genericProductSubspaceInclusion_step18

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step18 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ (C : ℕ → F ⊗[K] A),
    (∀ t : ℕ, C t = ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    (Submodule.span F {C e * g (-(z : ℤ))} * D (z - 1) ≤
      (Submodule.span F {C (e + 1)} * D (z - 1)) ⊔ D (z + e - 1)) →
    ∀ s : Fin (e + 2) → F ⊗[K] A, Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ p : F ⊗[K] A, p = (List.ofFn (fun i : Fin e => s ⟨i.val, by omega⟩)).prod →
    Submodule.span F {p * s ⟨e, by omega⟩} * D (z - 1) ≤
      (Submodule.span F {p * s ⟨e + 1, by omega⟩} * D (z - 1)) ⊔ D (z + e - 1) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD k _ C hC e z _ _ hz h s hs hrow p hp
  obtain ⟨σ, hfirst, hleft, hright⟩ :=
    LaleAux.genericProductSubspaceInclusion_step18.match_rows g hz s hs hrow
  obtain ⟨φ, ρ, hsmul, hfix, hg'⟩ :=
    LaleAux.genericProductSubspaceInclusion_step18.rename_rows a g hg σ
  have hprefix : φ (C e) = p := by
    rw [hC, hp]
    exact LaleAux.genericProductSubspaceInclusion_step18.map_prefix g e φ.toMonoidHom
      (fun i : Fin e => s ⟨i.val, by omega⟩) (fun i => (hg' _).trans (hfirst i))
  rw [LaleAux.genericProductSubspaceInclusion_step15.prefix_succ g C hC e] at h
  have h' := LaleAux.genericProductSubspaceInclusion_step18.rename_inclusion φ ρ hsmul
    (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))
    (by rintro _ ⟨j, rfl⟩; exact hfix (a j)) D hD h
  simpa only [map_mul, hprefix, hg', hleft, hright] using h'
end

section
namespace LaleAux.genericProductSubspaceInclusion_step19
open scoped Pointwise
open Submodule

variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

/-- Left multiplication by a word of length `d` raises the degree of the error by `d`. -/
theorem prepend (V W : Submodule F R) {r x y : R} {d m : ℕ}
    (hr : r ∈ V ^ d) (h : span F {x} * W ≤ (span F {y} * W) ⊔ V ^ m) :
    span F {r * x} * W ≤ (span F {r * y} * W) ⊔ V ^ (d + m) := by
  have h' := mul_le_mul_right h (span F {r})
  rw [Submodule.mul_sup, ← mul_assoc, ← mul_assoc (span F {r}) (span F {y}),
    span_mul_span, span_mul_span, Set.singleton_mul_singleton, Set.singleton_mul_singleton] at h'
  rw [pow_add]
  exact h'.trans (sup_le_sup le_rfl (mul_le_mul_left ((span_singleton_le_iff_mem r _).mpr hr) _))

/-- The ordered product of `d` letters in `V` belongs to the `d`-th power. -/
theorem prefix_mem (V : Submodule F R) {d : ℕ} (u : Fin d → R) (hu : ∀ i, u i ∈ V) :
    (List.ofFn u).prod ∈ V ^ d := by
  rw [List.ofFn_eq_map]
  simpa only [List.length_finRange] using
    LaleAux.genericProductSubspaceInclusion_step3.word_mem_pow V u hu (List.finRange d)
end LaleAux.genericProductSubspaceInclusion_step19

open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step19 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    (∀ t : Fin (e + 2) → F ⊗[K] A, Function.Injective t →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ t l = g i) →
      ∀ q : F ⊗[K] A, q = (List.ofFn (fun i : Fin e => t ⟨i.val, by omega⟩)).prod →
      Submodule.span F {q * t ⟨e, by omega⟩} * D (z - 1) ≤
        (Submodule.span F {q * t ⟨e + 1, by omega⟩} * D (z - 1)) ⊔ D (z + e - 1)) →
    ∀ f : ℕ, e ≤ f →
    ∀ s : Fin (f + 2) → F ⊗[K] A, Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ p : F ⊗[K] A, p = (List.ofFn (fun i : Fin f => s ⟨i.val, by omega⟩)).prod →
    Submodule.span F {p * s ⟨f, by omega⟩} * D (z - 1) ≤
      (Submodule.span F {p * s ⟨f + 1, by omega⟩} * D (z - 1)) ⊔ D (z + f - 1) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD k _ e z _ _ hz hshort f hef s hs hrow p hp
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hef
  rw [Nat.add_comm] at hd
  subst f
  let V := Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))
  have hsV (l : Fin (d + e + 2)) : s l ∈ V := by
    obtain ⟨i, _, hi⟩ := hrow l
    rw [hi, hg]
    exact LaleAux.genericProductSubspaceInclusion_step3.generic_mem a
      (fun j => algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j)))
  let t (i : Fin (e + 2)) := s (Fin.natAdd d i)
  let q := (List.ofFn (fun i : Fin e => t ⟨i.val, by omega⟩)).prod
  have hq := hshort t (hs.comp (Fin.natAdd_injective (e + 2) d))
    (fun i => hrow (Fin.natAdd d i)) q rfl
  let u (i : Fin d) := s ⟨i.val, by omega⟩
  let r := (List.ofFn u).prod
  have hr : r ∈ V ^ d := LaleAux.genericProductSubspaceInclusion_step19.prefix_mem V u
    (fun i => hsV _)
  rw [List.ofFn_add, List.prod_append] at hp
  change p = r * q at hp
  rw [hD (z + e - 1)] at hq
  rw [hp, mul_assoc r q, mul_assoc r q, hD (z + (d + e) - 1),
    show z + (d + e) - 1 = d + (z + e - 1) by omega]
  exact LaleAux.genericProductSubspaceInclusion_step19.prepend V (D (z - 1)) hr hq
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion_step20 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ e z : ℕ, e < k → z < k → 0 < z →
    (∀ f : ℕ, e ≤ f →
      ∀ s : Fin (f + 2) → F ⊗[K] A, Function.Injective s →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
      ∀ p : F ⊗[K] A, p = (List.ofFn (fun i : Fin f => s ⟨i.val, by omega⟩)).prod →
      Submodule.span F {p * s ⟨f, by omega⟩} * D (z - 1) ≤
        (Submodule.span F {p * s ⟨f + 1, by omega⟩} * D (z - 1)) ⊔ D (z + f - 1)) →
    ∀ f : ℕ, k ≤ f →
    ∀ s : Fin (f + 2) → F ⊗[K] A, Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ p : F ⊗[K] A, p = (List.ofFn (fun i : Fin f => s ⟨i.val, by omega⟩)).prod →
    ∀ u ∈ D k, ∃ v ∈ D k, ∃ w ∈ D (f + k),
      p * s ⟨f, by omega⟩ * u = p * s ⟨f + 1, by omega⟩ * v + w := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D hD k _ e z he hz hzpos hprev f hf s hs hrow p hp u hu
  have hmul (i j : ℕ) : D i * D j = D (i + j) := by
    rw [hD i, hD j, hD (i + j), pow_add]
  have h := hprev f (he.le.trans hf) s hs hrow p hp
  have h' := mul_le_mul_left h (D (k - z + 1))
  rw [Submodule.sup_mul, mul_assoc, mul_assoc _ (D (z - 1)),
    hmul (z - 1), hmul (z + f - 1),
    show z - 1 + (k - z + 1) = k by omega,
    show z + f - 1 + (k - z + 1) = f + k by omega] at h'
  obtain ⟨y, hy, w, hw, heq⟩ := Submodule.mem_sup.mp
    (h' (Submodule.mem_span_singleton_mul.mpr ⟨u, hu, rfl⟩))
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_span_singleton_mul.mp hy
  exact ⟨v, hv, w, hw, heq.symm⟩
end


open scoped BigOperators Pointwise TensorProduct

theorem genericProductSubspaceInclusion :
    ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      ((algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j)) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ k : ℕ,
    (¬ LinearIndependent F (fun q : Fin k × Fin k =>
      ((List.range q.1.val).map (fun i => g ((i : ℤ) + 1))).prod *
      ((List.range q.2.val).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod)) →
    ∀ f : ℕ, k ≤ f →
    ∀ s : Fin (f + 2) → F ⊗[K] A, Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ p : F ⊗[K] A, p = (List.ofFn (fun i : Fin f => s ⟨i.val, by omega⟩)).prod →
    ∀ u ∈ D k, ∃ v ∈ D k, ∃ w ∈ D (f + k),
      p * s ⟨f, by omega⟩ * u = p * s ⟨f + 1, by omega⟩ * v + w := by
  intro K A _ _ _ hdim n hn a ha₁ ha F _ _ _ _ _ g hg D hD k hdep
  obtain ⟨C,hC⟩ : ∃ C : ℕ → F ⊗[K] A, ∀ t, C t =
      ((List.range t).map (fun i => g ((i : ℤ) + 1))).prod := ⟨_, fun t => rfl⟩
  obtain ⟨B,hB⟩ : ∃ B : ℕ → F ⊗[K] A, ∀ j, B j =
      ((List.range j).reverse.map (fun i => g (-((i : ℤ) + 1)))).prod := ⟨_, fun j => rfl⟩
  have h2 := genericProductSubspaceInclusion_step2 K A hdim n hn a ha₁ ha F g hg D hD
  have h3 := genericProductSubspaceInclusion_step3 K A hdim n hn a ha₁ ha F g hg D hD h2 k hdep C B hC hB
  have h4 := genericProductSubspaceInclusion_step4 K A hdim n hn a ha₁ ha F g hg D hD k hdep C B hC hB
  have h5 := genericProductSubspaceInclusion_step5 K A hdim n hn a ha₁ ha F g hg D hD k hdep C B hC hB
  have h6 := genericProductSubspaceInclusion_step6 K A hdim n hn a ha₁ ha F g hg D hD C hC
  have h7 := genericProductSubspaceInclusion_step7 K A hdim n hn a ha₁ ha F g hg D hD C hC
  have h8 := genericProductSubspaceInclusion_step8 K A hdim n hn a ha₁ ha F g hg D hD k hdep C B hC hB
  obtain ⟨e,z,he,hpos,hz,hrel⟩ := genericProductSubspaceInclusion_step9 K A hdim n hn a ha₁ ha F
    g hg D hD k hdep C B hC hB h3 h4 h5 h6 h7 h8
  have hze : 0 < z + e := Nat.lt_add_right e hpos
  obtain ⟨x,hx⟩ : ∃ x : ℤ × Fin n → F, ∀ t, x t =
      algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X t) := ⟨_, fun t => rfl⟩
  obtain ⟨Y,hY,L,hL,hcomp,hind,hgen,T,hT⟩ := genericProductSubspaceInclusion_step10 K A hdim n hn a
    ha₁ ha F g hg D hD k hdep C B hC hB e z he hz hze hrel x hx
  obtain ⟨WL,hW⟩ := genericProductSubspaceInclusion_step11 K A hdim n hn a ha₁ ha F g hg D hD
    k hdep C B hC hB e z he hz hze hrel x hx Y hY L hL hcomp hind hgen T hT
  have h12 := genericProductSubspaceInclusion_step12 K A hdim n hn a ha₁ ha F g hg D hD
    k hdep C B hC hB e z he hz hze hrel
  have h13 := genericProductSubspaceInclusion_step13 K A hdim n hn a ha₁ ha F g hg D hD k hdep B hB z
  have hrows : ∀ (t : ℤ) (j : Fin n), (∀ i : Fin (z - 1), t ≠ -((i.val : ℤ) + 1)) →
      algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (t,j)) ∈ L := by
    intro t j ht
    cases hY
    refine hx (t,j) ▸ hL.symm ▸ IntermediateField.subset_adjoin K _ ⟨(t,j), ?_, rfl⟩
    intro h
    cases t with
    | ofNat m => exact Int.not_lt_of_ge (Int.natCast_nonneg m) h.2
    | negSucc m =>
      have hm : m + 1 < z := Int.ofNat_lt.mp (Int.lt_of_neg_lt_neg h.1)
      exact ht ⟨m, Nat.lt_sub_iff_add_lt.mpr hm⟩ rfl
  obtain ⟨v,hv,hsum⟩ := genericProductSubspaceInclusion_step14 K A hdim n hn a ha₁ ha F g hg D hD
    k hdep C B hC hB e z he hz hpos hrel h13.1 L hrows
  have h15 := genericProductSubspaceInclusion_step15 K A hdim n hn a ha₁ ha F g hg D hD
    k hdep C B hC hB e z he hz hpos hrel h12.2 L T hT WL hW v hv hsum
  have h16 := genericProductSubspaceInclusion_step16 K A hdim n hn a ha₁ ha F g hg D hD
    k hdep C B hC hB e z he hz hpos hrel x hx Y hY L hL hind h13.2 T hT WL hW v hv h15
  apply genericProductSubspaceInclusion_step20 K A hdim n hn a ha₁ ha F g hg D hD k hdep e z he hz hpos
  apply genericProductSubspaceInclusion_step19 K A hdim n hn a ha₁ ha F g hg D hD k hdep e z he hz hpos
  apply genericProductSubspaceInclusion_step18 K A hdim n hn a ha₁ ha F g hg D hD k hdep C hC e z he hz hpos
  apply genericProductSubspaceInclusion_step17 K A hdim n hn a ha₁ ha F g hg D hD k hdep C hC e z he hz hpos
  intro w
  have hp := LaleAux.genericProductSubspaceInclusion_step15.prefix_succ g C hC e
  have hs := LaleAux.genericProductSubspaceInclusion_step15.span_left_image (C e * g ((e : ℤ) + 1)) (D (z - 1))
  have hleft := (congrArg (fun b => Submodule.span F {b} * D (z - 1)) hp).trans hs.symm
  have heq := (congrArg (fun U => U ⊔ D (z + e - 1)) hleft).trans hW
  have hmap := LaleAux.genericProductSubspaceInclusion_step11.extension_on_one L T hT
  refine heq.symm ▸ Submodule.subset_span ?_
  exact ⟨v w, (h16 w).2, (congrFun hmap (v w)).trans (hv w)⟩

section
namespace LaleAux.genericProductsLinearIndependent_step1
/-- A dependence on pairs of natural numbers already occurs on a finite square. -/
theorem dependent_square {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (v : ℕ × ℕ → M) (h : ¬ LinearIndependent F v) :
    ∃ k : ℕ, ¬ LinearIndependent F (fun q : Fin k × Fin k => v (q.1.val, q.2.val)) := by
  obtain ⟨s, hs⟩ := not_forall.mp (mt linearIndependent_iff_finset_linearIndependent.mpr h)
  let b : ℕ × ℕ → ℕ := fun q => max q.1 q.2
  let k := s.sup b + 1
  have bound (q : ↥s) : b q.val < k := Nat.lt_succ_of_le (Finset.le_sup (f := b) q.property)
  let e : ↥s → Fin k × Fin k := fun q =>
    (⟨q.val.1, lt_of_le_of_lt (le_max_left _ _) (bound q)⟩,
     ⟨q.val.2, lt_of_le_of_lt (le_max_right _ _) (bound q)⟩)
  have he : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext (congrArg (fun q : Fin k × Fin k => (q.1.val, q.2.val)) hxy)
  exact ⟨k, fun hli => hs (hli.comp e he)⟩
end LaleAux.genericProductsLinearIndependent_step1

open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step1 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    (¬ LinearIndependent F (fun q : ℕ × ℕ =>
      ((List.range q.1).map (fun i : ℕ => g ((i : ℤ) + 1))).prod *
      ((List.range q.2).reverse.map (fun i : ℕ => g (-((i : ℤ) + 1)))).prod)) →
    ∃ k : ℕ,
      (¬ LinearIndependent F (fun q : Fin k × Fin k =>
        ((List.range q.1.val).map (fun i : ℕ => g ((i : ℤ) + 1))).prod *
        ((List.range q.2.val).reverse.map (fun i : ℕ => g (-((i : ℤ) + 1)))).prod)) ∧
      ∀ D : ℕ → Submodule F (F ⊗[K] A),
      (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
      ∀ f : ℕ, k ≤ f →
      ∀ s : Fin (f + 2) → F ⊗[K] A, Function.Injective s →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
      ∀ p : F ⊗[K] A, p = (List.ofFn (fun i : Fin f => s ⟨i.val, by omega⟩)).prod →
      ∀ u ∈ D k, ∃ v ∈ D k, ∃ w ∈ D (f + k),
        p * s ⟨f, by omega⟩ * u = p * s ⟨f + 1, by omega⟩ * v + w := by
  intro K A _ _ _ hdim n hn a ha hadj F _ _ _ _ _ g hg hdep
  obtain ⟨k, hk⟩ := LaleAux.genericProductsLinearIndependent_step1.dependent_square _ hdep
  refine ⟨k, hk, ?_⟩
  intro D hD
  refine genericProductSubspaceInclusion K A hdim n hn a ha hadj F g hg D hD k ?_
  simpa only [LaleAux.genericProductSubspaceInclusion_step14.cast_range_list,
    List.map_map, Function.comp_def] using hk
end

section
namespace LaleAux.genericProductsLinearIndependent_step2
/-- Specializing the chosen rows to the identity shows the generic minor
is nonzero, hence invertible over the field of fractions. -/
theorem generic_minor (K F : Type*) [Field K] [Field F] {n : ℕ}
    [Algebra (MvPolynomial (ℤ × Fin n) K) F]
    [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F]
    (row : Fin n → ℤ) (hr : Function.Injective row) :
    IsUnit (Matrix.of (fun i j : Fin n =>
      algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (row i, j)))).det := by
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (ℤ × Fin n) K) :=
    Matrix.of fun i j => MvPolynomial.X (row i, j)
  let e := MvPolynomial.eval (fun p : ℤ × Fin n => if p.1 = row p.2 then (1 : K) else 0)
  have he : e.mapMatrix P = 1 := by
    ext i j
    change e (MvPolynomial.X (row i, j)) = (1 : Matrix (Fin n) (Fin n) K) i j
    simp [e, Matrix.one_apply, hr.eq_iff]
  have hP : P.det ≠ 0 := by
    intro h
    have he' := e.map_det P
    rw [h, map_zero, he, Matrix.det_one] at he'
    exact zero_ne_one he'
  let φ := algebraMap (MvPolynomial (ℤ × Fin n) K) F
  change IsUnit (φ.mapMatrix P).det
  rw [← φ.map_det, isUnit_iff_ne_zero]
  intro h
  apply hP
  apply IsFractionRing.injective (MvPolynomial (ℤ × Fin n) K) F
  rw [map_zero]
  exact h
end LaleAux.genericProductsLinearIndependent_step2

namespace LaleAux.genericProductsLinearIndependent_step2
/-- Inverting the coefficient matrix expresses each original vector as
an explicit linear combination of the new vectors. -/
theorem span_rows {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {n : ℕ} (B : Matrix (Fin n) (Fin n) F) (hB : IsUnit B.det)
    (v w : Fin n → M) (hw : ∀ i, w i = ∑ j, B i j • v j) :
    Submodule.span F (Set.range v) = Submodule.span F (Set.range w) := by
  have hv (j : Fin n) : v j = ∑ i, B⁻¹ j i • w i := by
    simp_rw [hw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul B hB]
    simp [Matrix.one_apply]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [hv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
end LaleAux.genericProductsLinearIndependent_step2

open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step2 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ (r : ℕ → F ⊗[K] A), Function.Injective r →
    (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) →
    ∀ t : ℕ, D 1 = Submodule.span F (Set.range (fun j : Fin n => r (t * n + j.val))) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g hg D hD r hr hrow t
  choose row hne hrow' using (fun i : Fin n => hrow (t * n + i.val))
  have hinj : Function.Injective row := by
    intro i j hij
    have heq : r (t * n + i.val) = r (t * n + j.val) := by
      rw [hrow' i, hrow' j, hij]
    exact Fin.ext (Nat.add_left_cancel (hr heq))
  rw [hD 1, pow_one]
  refine LaleAux.genericProductsLinearIndependent_step2.span_rows _
    (LaleAux.genericProductsLinearIndependent_step2.generic_minor K F row hinj) _ _ ?_
  intro i
  rw [hrow' i, hg]
  simp only [Matrix.of_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end

section
namespace LaleAux.genericProductsLinearIndependent_step3
open scoped Pointwise

/-- Expand a subspace power using a separate spanning family for each factor. -/
theorem block_power {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (V : Submodule F R) {n k : ℕ} (x : Fin k → Fin n → R)
    (hx : ∀ t, V = Submodule.span F (Set.range (x t))) :
    V ^ k = Submodule.span F (Set.range (fun w : Fin k → Fin n =>
      (List.ofFn (fun t => x t (w t))).prod)) := by
  induction k with
  | zero =>
    simp only [pow_zero, List.ofFn_zero, List.prod_nil, Set.range_const,
      Submodule.one_eq_span]
  | succ k ih =>
    rw [pow_succ', ih (fun i => x i.succ) (fun i => hx i.succ), hx 0,
      Submodule.span_mul_span]
    apply congrArg (Submodule.span F)
    ext z
    rw [Set.mem_mul]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
      refine ⟨Fin.cons j w, ?_⟩
      simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨w, rfl⟩
      refine ⟨_, ⟨w 0, rfl⟩, _, ⟨fun i => w i.succ, rfl⟩, ?_⟩
      simp only [List.ofFn_succ, List.prod_cons]
end LaleAux.genericProductsLinearIndependent_step3

open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step3 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ (r : ℕ → F ⊗[K] A), Function.Injective r →
    (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) →
    (∀ t : ℕ, D 1 = Submodule.span F (Set.range (fun j : Fin n => r (t * n + j.val)))) →
    ∀ k : ℕ,
      D k = Submodule.span F (Set.range (fun w : Fin k → Fin n =>
        (List.ofFn (fun t : Fin k => r ((t.val + 1) * n + (w t).val))).prod)) ∧
      ∀ w : Fin k → Fin n,
        Function.Injective (fun t : Fin k => (t.val + 1) * n + (w t).val) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D hD r _ _ hblock k
  constructor
  · have hpow : D k = D 1 ^ k := by rw [hD k, hD 1, pow_one]
    rw [hpow]
    exact LaleAux.genericProductsLinearIndependent_step3.block_power (D 1)
      (fun (t : Fin k) (j : Fin n) => r ((t.val + 1) * n + j.val))
      (fun t => hblock (t.val + 1))
  · intro w
    have hdiv (t : Fin k) : ((t.val + 1) * n + (w t).val) / n = t.val + 1 := by
      rw [Nat.mul_comm (t.val + 1) n, Nat.mul_add_div hn, Nat.div_eq_of_lt (w t).isLt, Nat.add_zero]
    intro t u heq
    apply Fin.ext
    exact Nat.succ.inj ((hdiv t).symm.trans ((congrArg (fun i : ℕ => i / n) heq).trans (hdiv u)))
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step4 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    ∀ (k : ℕ) (s : Fin k → F ⊗[K] A), Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
      Submodule.span F {S} * D (0 + k) ≤
        (Submodule.span F {S * 1} * D k) ⊔ D (0 + 2 * k - 1) := by
  norm_num
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step5 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k : ℕ) (s : Fin k → F ⊗[K] A), Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
    ∀ (m : ℕ) (p : Fin m → F ⊗[K] A), Function.Injective p →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) →
    (∀ (u : Fin k) (v : Fin m), s u ≠ p v) →
    ∀ P : F ⊗[K] A, P = (List.ofFn p).prod →
    (Submodule.span F {S} * D (m + k) ≤
      (Submodule.span F {S * P} * D k) ⊔ D (m + 2 * k - 1)) →
    Submodule.span F {S} * D (m + k + 1) ≤
      (Submodule.span F {S * P} * D (k + 1)) ⊔ D (m + 2 * k) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D hD k s _ _ S _ m p _ _ _ P hP ih
  by_cases hzero : m + 2 * k = 0
  · have hm : m = 0 := by omega
    subst m
    rw [hP, List.ofFn_zero, List.prod_nil, mul_one, Nat.zero_add]
    exact le_sup_left
  have hsucc (d : ℕ) : D d * D 1 = D (d + 1) := by
    rw [hD d, hD 1, hD (d + 1), pow_one, pow_succ]
  have h := mul_le_mul_left ih (D 1)
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, hsucc (m + k), hsucc k,
    hsucc (m + 2 * k - 1), Nat.sub_add_cancel (by omega : 1 ≤ m + 2 * k)] at h
  exact h
end

section
namespace LaleAux.genericProductsLinearIndependent_step6
open scoped TensorProduct

/-- Project onto the variable in a specified row and column, using the selector
for monomials with just one factor. -/
theorem select_variable {σ : Type*} [DecidableEq σ] (K F : Type*) [Field K] [Field F]
    [Algebra K F] [Algebra (MvPolynomial σ K) F]
    [IsScalarTower K (MvPolynomial σ K) F] [IsFractionRing (MvPolynomial σ K) F]
    (w : σ) :
    ∃ L : F →ₗ[K] F, ∀ v : σ,
      L (algebraMap (MvPolynomial σ K) F (MvPolynomial.X v)) = if v = w then 1 else 0 := by
  have hi : Function.Injective (fun v : σ => ∏ _ : Unit,
      algebraMap (MvPolynomial σ K) F (MvPolynomial.X v)) := by
    simp only [Fintype.prod_unique]
    exact (IsFractionRing.injective (MvPolynomial σ K) F).comp MvPolynomial.X_injective
  simpa only [Fintype.prod_unique] using
    LaleAux.genericProductSubspaceInclusion_step7.monomial_selector K F
      (fun v : σ => fun _ : Unit => v) hi w

/-- The coefficient of the variable in column `j₀` of row `i` detects that
row, since `a j₀ = 1`. -/
theorem rows_injective {K A F : Type*} [Field K] [Ring A] [Algebra K A] [Nontrivial A]
    [Field F] [Algebra K F] {n : ℕ}
    [Algebra (MvPolynomial (ℤ × Fin n) K) F]
    [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
    [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F]
    (a : Fin n → A) (j₀ : Fin n) (ha : a j₀ = 1) (g : ℤ → F ⊗[K] A)
    (hg : ∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) :
    Function.Injective g := by
  intro i r h
  by_contra hir
  obtain ⟨L, hL⟩ := select_variable K F (i, j₀)
  rw [hg i, hg r] at h
  have he := congrArg (TensorProduct.map L (LinearMap.id : A →ₗ[K] A)) h
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, hL] at he
  have hterm (j : Fin n) : ((if j = j₀ then (1 : F) else 0) ⊗ₜ[K] a j) =
      if j = j₀ then (1 : F) ⊗ₜ[K] (1 : A) else 0 := by
    by_cases hj : j = j₀ <;> simp [hj, ha]
  simp [Ne.symm hir, hterm] at he
end LaleAux.genericProductsLinearIndependent_step6

namespace LaleAux.genericProductsLinearIndependent_step6
/-- Beyond a nonnegative bound all rows avoid both finite families. -/
theorem fresh_rows {R : Type*} (g : ℤ → R) (hg : Function.Injective g) {k d : ℕ}
    (s : Fin k → R) (p : Fin d → R) :
    ∃ b : ℤ, 0 ≤ b ∧ ∀ i : ℤ, b < i → (∀ u, s u ≠ g i) ∧ (∀ v, p v ≠ g i) := by
  have hf := ((Set.finite_range s).union (Set.finite_range p)).preimage hg.injOn
  obtain ⟨b, hb⟩ := (hf.insert 0).bddAbove
  refine ⟨b, hb (Set.mem_insert 0 _), ?_⟩
  intro i hi
  constructor
  · intro u hu
    exact (not_le.mpr hi) (hb (Set.mem_insert_of_mem _ (Or.inl ⟨u, hu⟩)))
  · intro v hv
    exact (not_le.mpr hi) (hb (Set.mem_insert_of_mem _ (Or.inr ⟨v, hv⟩)))

/-- Keep the given prefix and fill all remaining positions with successive
positive rows above the bound for the old entries. -/
theorem extend_rows {R : Type*} (g : ℤ → R) (hg : Function.Injective g) {k d l : ℕ}
    (hdl : d ≤ l) (s : Fin k → R) (p : Fin d → R) (hp : Function.Injective p)
    (hrow : ∀ v, ∃ i : ℤ, i ≠ 0 ∧ p v = g i) (hsp : ∀ u v, s u ≠ p v) :
    ∃ q : Fin l → R, (∀ v : Fin d, q ⟨v.val, by omega⟩ = p v) ∧
      Function.Injective q ∧ (∀ v, ∃ i : ℤ, i ≠ 0 ∧ q v = g i) ∧
      (∀ u v, s u ≠ q v) := by
  obtain ⟨b, hb, hf⟩ := fresh_rows g hg s p
  let row (v : Fin l) : ℤ := b + v.val + 1
  have hgt (v : Fin l) : b < row v := by unfold row; omega
  let q (v : Fin l) := if h : v.val < d then p ⟨v.val, h⟩ else g (row v)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · intro v
    exact dif_pos v.isLt
  · intro v w he
    unfold q at he
    split_ifs at he with hv hw hw
    · have hval := congrArg Fin.val (hp he)
      exact Fin.ext hval
    · exact ((hf _ (hgt w)).2 _ he).elim
    · exact ((hf _ (hgt v)).2 _ he.symm).elim
    · have h := hg he
      unfold row at h
      exact Fin.ext (by omega)
  · intro v
    unfold q
    split
    · exact hrow _
    · exact ⟨row v, ne_of_gt (lt_of_le_of_lt hb (hgt v)), rfl⟩
  · intro u v
    unfold q
    split
    · exact hsp u _
    · exact (hf _ (hgt v)).1 u
end LaleAux.genericProductsLinearIndependent_step6

open scoped BigOperators TensorProduct

theorem genericProductsLinearIndependent_step6 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (k : ℕ) (s : Fin k → F ⊗[K] A), Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ (m : ℕ) (p : Fin (m + 1) → F ⊗[K] A), Function.Injective p →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) →
    (∀ (u : Fin k) (v : Fin (m + 1)), s u ≠ p v) →
    ∃ p' : Fin (m + n) → F ⊗[K] A,
      (∀ v : Fin (m + 1), p' ⟨v.val, by omega⟩ = p v) ∧
      Function.Injective p' ∧
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) ∧
      (∀ (u : Fin k) (v : Fin (m + n)), s u ≠ p' v) := by
  intro K A _ _ _ hdim n hn a ha _ F _ _ _ _ _ g hg k s _ _ m p hp hrow hsp
  have : Nontrivial A := LaleAux.genericProductSubspaceInclusion_step3.nontrivial_of_gk hdim
  have hinj := LaleAux.genericProductsLinearIndependent_step6.rows_injective a ⟨0, hn⟩ ha g hg
  exact LaleAux.genericProductsLinearIndependent_step6.extend_rows g hinj
    (show m + 1 ≤ m + n by omega) s p hp hrow hsp
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step7 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k m : ℕ) (p' : Fin (m + n) → F ⊗[K] A),
    Function.Injective p' →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) →
    D 1 = Submodule.span F (Set.range (fun j : Fin n =>
      p' ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩)) →
    D (k + 1) = D 1 * D k ∧
      D 1 * D k = ⨆ j : Fin n,
        Submodule.span F {p' ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩} * D k := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D hD k m p' _ _ hspan
  constructor
  · rw [hD (k + 1), hD 1, hD k, pow_one, pow_succ']
  · rw [hspan, Submodule.span_range_eq_iSup, Submodule.iSup_mul]
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step8 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k : ℕ) (s : Fin k → F ⊗[K] A), Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
    ∀ (m : ℕ) (p' : Fin (m + n) → F ⊗[K] A), Function.Injective p' →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) →
    (∀ (u : Fin k) (v : Fin (m + n)), s u ≠ p' v) →
    ∀ P : F ⊗[K] A, P = (List.ofFn (fun i : Fin m => p' ⟨i.val, by omega⟩)).prod →
    (D (k + 1) = D 1 * D k ∧
      D 1 * D k = ⨆ j : Fin n,
        Submodule.span F {p' ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩} * D k) →
    Submodule.span F {S * P} * D (k + 1) ≤
      (Submodule.span F {S * P} * (⨆ j : Fin n,
        Submodule.span F {p' ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩} * D k)) ⊔
      D (m + 2 * k) := by
  simp_all
end

section
namespace LaleAux.genericProductsLinearIndependent_step9
/-- Follow the first `m` entries of `p` by entries of indices `m+t` and `m`,
with the `s` block at the very beginning. Indices here start at zero. -/
theorem choose_factors {R : Type*} [Monoid R] (g : ℤ → R) {k m n : ℕ}
    (s : Fin k → R) (hs : Function.Injective s)
    (hsg : ∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i)
    (p : Fin (m + n) → R) (hp : Function.Injective p)
    (hpg : ∀ l, ∃ i : ℤ, i ≠ 0 ∧ p l = g i)
    (hsp : ∀ u v, s u ≠ p v) (t : Fin n) (ht : 0 < t.val) :
    ∃ b : Fin (k + m + 2) → R, Function.Injective b ∧
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ b l = g i) ∧
      (List.ofFn s).prod * (List.ofFn (fun i : Fin m => p ⟨i.val, by omega⟩)).prod =
        (List.ofFn (fun i : Fin (k + m) => b ⟨i.val, by omega⟩)).prod ∧
      b ⟨k + m, by omega⟩ = p ⟨m + t.val, by omega⟩ ∧
      b ⟨k + m + 1, by omega⟩ = p ⟨m, by omega⟩ := by
  let idx : Fin (m + 2) → Fin (m + n) := fun i =>
    if h : i.val < m then ⟨i.val, by omega⟩
    else if i.val = m then ⟨m + t.val, by omega⟩ else ⟨m, by omega⟩
  have hi : Function.Injective idx := by
    intro i j hij
    have he := congrArg Fin.val hij
    dsimp only [idx] at he
    split_ifs at he <;> simp only at he <;> omega
  let q : Fin (m + 2) → R := fun i => p (idx i)
  let b := Fin.append s q
  have hb : Function.Injective b :=
    Fin.append_injective_iff.mpr ⟨hs, hp.comp hi, fun i j => hsp i (idx j)⟩
  refine ⟨b, hb, ?_, ?_, ?_, ?_⟩
  · change ∀ l : Fin (k + (m + 2)), ∃ i : ℤ, i ≠ 0 ∧ Fin.append s q l = g i
    intro l
    induction l using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hsg i
    | right j => rw [Fin.append_right]; exact hpg (idx j)
  · let p₀ : Fin m → R := fun i => p ⟨i.val, by omega⟩
    have he : (fun i : Fin (k + m) => b ⟨i.val, by omega⟩) = Fin.append s p₀ := by
      funext i
      induction i using Fin.addCases with
      | left j =>
        change Fin.append s q (Fin.castAdd (m + 2) j) = _
        rw [Fin.append_left, Fin.append_left]
      | right j =>
        change Fin.append s q (Fin.natAdd k (⟨j.val, by omega⟩ : Fin (m + 2))) = _
        rw [Fin.append_right, Fin.append_right]
        simp only [q, idx, j.isLt, dif_pos, p₀]
    rw [he, List.ofFn_fin_append, List.prod_append]
  · change Fin.append s q (Fin.natAdd k (⟨m, by omega⟩ : Fin (m + 2))) = _
    rw [Fin.append_right]
    simp [q, idx]
  · change Fin.append s q (Fin.natAdd k (⟨m + 1, by omega⟩ : Fin (m + 2))) = _
    rw [Fin.append_right]
    simp [q, idx]
end LaleAux.genericProductsLinearIndependent_step9

open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step9 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ k : ℕ,
    (∀ f : ℕ, k ≤ f →
      ∀ b : Fin (f + 2) → F ⊗[K] A, Function.Injective b →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ b l = g i) →
      ∀ x : F ⊗[K] A, x = (List.ofFn (fun i : Fin f => b ⟨i.val, by omega⟩)).prod →
      ∀ u ∈ D k, ∃ v ∈ D k, ∃ w ∈ D (f + k),
        x * b ⟨f, by omega⟩ * u = x * b ⟨f + 1, by omega⟩ * v + w) →
    ∀ s : Fin k → F ⊗[K] A, Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
    ∀ (m : ℕ) (p' : Fin (m + n) → F ⊗[K] A), Function.Injective p' →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) →
    (∀ (u : Fin k) (v : Fin (m + n)), s u ≠ p' v) →
    ∀ P : F ⊗[K] A, P = (List.ofFn (fun i : Fin m => p' ⟨i.val, by omega⟩)).prod →
    ∀ t : Fin n, 0 < t.val →
      Submodule.span F {S * P * p' ⟨m + t.val, Nat.add_lt_add_left t.isLt m⟩} * D k ≤
        (Submodule.span F {S * P * p' ⟨m, by omega⟩} * D k) ⊔ D (m + 2 * k) := by
  intro K A _ _ _ hGK n hn a ha hgen F _ _ _ _ _ g hg D hD k hlemma
  intro s hs hsg S hS m p' hp hpg hsp P hP t ht
  obtain ⟨b, hb, hbg, hprod, hbt, hb0⟩ :=
    LaleAux.genericProductsLinearIndependent_step9.choose_factors g s hs hsg p' hp hpg hsp t ht
  have h := hlemma (k + m) (by omega) b hb hbg (S * P) (by rw [hS, hP]; exact hprod)
  rw [hbt, hb0, show k + m + k = m + 2 * k by omega] at h
  rw [← LaleAux.genericProductSubspaceInclusion_step15.span_left_image, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, hv, w, hw, heq⟩ := h u hu
  exact Submodule.mem_sup.mpr ⟨_, Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hv,
    w, hw, heq.symm⟩
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step10 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k : ℕ) (s : Fin k → F ⊗[K] A), Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
    ∀ (m : ℕ) (p' : Fin (m + n) → F ⊗[K] A), Function.Injective p' →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) →
    (∀ (u : Fin k) (v : Fin (m + n)), s u ≠ p' v) →
    ∀ P : F ⊗[K] A, P = (List.ofFn (fun i : Fin m => p' ⟨i.val, by omega⟩)).prod →
    Submodule.span F {S * P * p' ⟨m, by omega⟩} * D k ≤
      (Submodule.span F {S * P * p' ⟨m, by omega⟩} * D k) ⊔ D (m + 2 * k) := by
  norm_num
end

section
namespace LaleAux.genericProductsLinearIndependent_step11
open scoped Pointwise

/-- Distribute the prefix over the block and use the common bound for its summands. -/
theorem combine_block {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {n : ℕ} (x : R) (b : Fin n → R) (V W : Submodule F R)
    (h : ∀ j, Submodule.span F {x * b j} * V ≤ W) :
    Submodule.span F {x} * (⨆ j, Submodule.span F {b j} * V) ≤ W := by
  rw [Submodule.mul_iSup]
  apply iSup_le
  intro j
  rw [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton]
  exact h j
end LaleAux.genericProductsLinearIndependent_step11

open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step11 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k : ℕ) (s : Fin k → F ⊗[K] A), Function.Injective s →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
    ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
    (Submodule.span F {S} * D (0 + k) ≤
      (Submodule.span F {S * 1} * D k) ⊔ D (0 + 2 * k - 1)) →
    (∀ (m : ℕ) (p : Fin (m + 1) → F ⊗[K] A), Function.Injective p →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) →
      (∀ (u : Fin k) (v : Fin (m + 1)), s u ≠ p v) →
      ∃ p' : Fin (m + n) → F ⊗[K] A,
        (∀ v : Fin (m + 1), p' ⟨v.val, by omega⟩ = p v) ∧
        Function.Injective p' ∧
        (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) ∧
        (∀ (u : Fin k) (v : Fin (m + n)), s u ≠ p' v)) →
    (∀ (m : ℕ) (p' : Fin (m + n) → F ⊗[K] A), Function.Injective p' →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p' l = g i) →
      (∀ (u : Fin k) (v : Fin (m + n)), s u ≠ p' v) →
      ∀ P : F ⊗[K] A, P = (List.ofFn (fun i : Fin m => p' ⟨i.val, by omega⟩)).prod →
        ((Submodule.span F {S} * D (m + k) ≤
            (Submodule.span F {S * P} * D k) ⊔ D (m + 2 * k - 1)) →
          Submodule.span F {S} * D (m + k + 1) ≤
            (Submodule.span F {S * P} * D (k + 1)) ⊔ D (m + 2 * k)) ∧
        (Submodule.span F {S * P} * D (k + 1) ≤
          (Submodule.span F {S * P} * (⨆ j : Fin n,
            Submodule.span F {p' ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩} * D k)) ⊔
          D (m + 2 * k)) ∧
        (∀ t : Fin n, 0 < t.val →
          Submodule.span F {S * P * p' ⟨m + t.val, Nat.add_lt_add_left t.isLt m⟩} * D k ≤
            (Submodule.span F {S * P * p' ⟨m, by omega⟩} * D k) ⊔ D (m + 2 * k)) ∧
        (Submodule.span F {S * P * p' ⟨m, by omega⟩} * D k ≤
          (Submodule.span F {S * P * p' ⟨m, by omega⟩} * D k) ⊔ D (m + 2 * k))) →
    ∀ (m : ℕ) (p : Fin m → F ⊗[K] A), Function.Injective p →
    (∀ l, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) →
    (∀ (u : Fin k) (v : Fin m), s u ≠ p v) →
    ∀ P : F ⊗[K] A, P = (List.ofFn p).prod →
      Submodule.span F {S} * D (m + k) ≤
        (Submodule.span F {S * P} * D k) ⊔ D (m + 2 * k - 1) := by
  intro K A _ _ _ hGK n hn a ha hgen F _ _ _ _ _ g hg D hD k s hs hsg S hS hbase hext hstep m
  induction m with
  | zero =>
    intro p hp hpg hsp P hP
    rw [hP, List.ofFn_zero, List.prod_nil]
    exact hbase
  | succ m ih =>
    intro p hp hpg hsp P hP
    obtain ⟨p', hagree, hp', hpg', hsp'⟩ := hext m p hp hpg hsp
    let q := fun i : Fin m => p' (Fin.castAdd n i)
    let Q := (List.ofFn q).prod
    have hpre : (fun i : Fin m => p i.castSucc) = q := by
      funext i
      exact (hagree i.castSucc).symm
    have hprod : P = Q * p' ⟨m, by omega⟩ := by
      rw [hP, List.ofFn_succ', List.prod_concat, hpre, ← hagree (Fin.last m)]
      rfl
    have hih := ih q (hp'.comp (Fin.castAdd_injective m n))
      (fun i => hpg' (Fin.castAdd n i)) (fun u i => hsp' u (Fin.castAdd n i)) Q rfl
    obtain ⟨hmul, hblock, hpos, hfirst⟩ := hstep m p' hp' hpg' hsp' Q rfl
    rw [Nat.succ_add m k, Nat.succ_add m (2 * k), Nat.succ_sub_one, hprod, ← mul_assoc]
    refine (hmul hih).trans (sup_le (hblock.trans (sup_le ?_ le_sup_right)) le_sup_right)
    apply LaleAux.genericProductsLinearIndependent_step11.combine_block (S * Q)
      (fun j : Fin n => p' ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩) (D k)
    intro j
    rcases Nat.eq_zero_or_pos j.val with hj | hj
    · have heq : (⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩ : Fin (m + n)) =
          ⟨m, by omega⟩ := Fin.ext (by simp [hj])
      rw [heq]
      exact hfirst
    · exact hpos j hj
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step12 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ m : ℕ, D m = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ m) →
    (∀ r : ℕ → F ⊗[K] A, Function.Injective r →
      (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) →
      ∀ t : ℕ, D 1 = Submodule.span F (Set.range (fun j : Fin n => r (t * n + j.val)))) →
    ∀ k : ℕ,
    (∀ r : ℕ → F ⊗[K] A, Function.Injective r →
      (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) →
      (∀ t : ℕ, D 1 = Submodule.span F (Set.range (fun j : Fin n => r (t * n + j.val)))) →
      D k = Submodule.span F (Set.range (fun w : Fin k → Fin n =>
        (List.ofFn (fun t : Fin k => r ((t.val + 1) * n + (w t).val))).prod)) ∧
      ∀ w : Fin k → Fin n, Function.Injective (fun t : Fin k => (t.val + 1) * n + (w t).val)) →
    ∃ r p : ℕ → F ⊗[K] A,
      Function.Injective r ∧ Function.Injective p ∧
      (∀ u v : ℕ, r u ≠ p v) ∧
      (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) ∧
      (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) ∧
      ∃ f : (Fin k → Fin n) → F ⊗[K] A,
        D k = Submodule.span F (Set.range f) ∧
        ∀ w : Fin k → Fin n,
          f w = (List.ofFn (fun t : Fin k => r ((t.val + 1) * n + (w t).val))).prod ∧
          Function.Injective (fun t : Fin k => (t.val + 1) * n + (w t).val) := by
  intro K A _ _ _ hGK n hn a ha _ F _ _ _ _ _ g hg D _ hblocks k hwords
  have hA : Nontrivial A := LaleAux.genericProductSubspaceInclusion_step3.nontrivial_of_gk hGK
  have hinj : Function.Injective g :=
    LaleAux.genericProductsLinearIndependent_step6.rows_injective a ⟨0, hn⟩ ha g hg
  let r : ℕ → F ⊗[K] A := fun u => g ((u : ℤ) + 1)
  let p : ℕ → F ⊗[K] A := fun v => g (-((v : ℤ) + 1))
  have hr : Function.Injective r := by
    intro u v h
    have he : (u : ℤ) + 1 = (v : ℤ) + 1 := hinj h
    omega
  have hp : Function.Injective p := by
    intro u v h
    have he : -((u : ℤ) + 1) = -((v : ℤ) + 1) := hinj h
    omega
  have hrp : ∀ u v, r u ≠ p v := by
    intro u v h
    have he : (u : ℤ) + 1 = -((v : ℤ) + 1) := hinj h
    omega
  have hrg : ∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i :=
    fun l => ⟨(l : ℤ) + 1, by omega, rfl⟩
  have hpg : ∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ p l = g i :=
    fun l => ⟨-((l : ℤ) + 1), by omega, rfl⟩
  obtain ⟨hspan, hindices⟩ := hwords r hr hrg (hblocks r hr hrg)
  exact ⟨r, p, hr, hp, hrp, hrg, hpg, fun w : Fin k → Fin n =>
    (List.ofFn (fun t : Fin k => r ((t.val + 1) * n + (w t).val))).prod,
    hspan, fun w => ⟨rfl, hindices w⟩⟩
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step13 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ k : ℕ,
    (∀ s : Fin k → F ⊗[K] A, Function.Injective s →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ s l = g i) →
      ∀ S : F ⊗[K] A, S = (List.ofFn s).prod →
      ∀ (m : ℕ) (b : Fin m → F ⊗[K] A), Function.Injective b →
      (∀ l, ∃ i : ℤ, i ≠ 0 ∧ b l = g i) →
      (∀ (u : Fin k) (v : Fin m), s u ≠ b v) →
      ∀ P : F ⊗[K] A, P = (List.ofFn b).prod →
        Submodule.span F {S} * D (m + k) ≤
          (Submodule.span F {S * P} * D k) ⊔ D (m + 2 * k - 1)) →
    ∀ (r p : ℕ → F ⊗[K] A), Function.Injective r → Function.Injective p →
    (∀ u v : ℕ, r u ≠ p v) →
    (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) →
    (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) →
    ∀ f : (Fin k → Fin n) → F ⊗[K] A,
    D k = Submodule.span F (Set.range f) →
    (∀ w : Fin k → Fin n,
      f w = (List.ofFn (fun t : Fin k => r ((t.val + 1) * n + (w t).val))).prod ∧
      Function.Injective (fun t : Fin k => (t.val + 1) * n + (w t).val)) →
    ∀ (w : Fin k → Fin n) (m : ℕ),
      Submodule.span F {f w} * D (m + k) ≤
        (Submodule.span F {f w * (List.ofFn (fun v : Fin m => p v.val)).prod} * D k) ⊔
          D (m + 2 * k - 1) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D _ k hInd
  intro r p hr hp hrp hrg hpg f _ hf w m
  let idx := fun t : Fin k => (t.val + 1) * n + (w t).val
  obtain ⟨hprod, hidx⟩ := hf w
  refine hInd (fun t => r (idx t)) ?_ (fun t => hrg (idx t)) (f w) hprod
    m (fun v => p v.val) ?_ (fun v => hpg v.val)
    (fun t v => hrp (idx t) v.val) _ rfl
  · intro i j hij
    exact hidx (hr hij)
  · intro i j hij
    exact Fin.ext (hp hij)
end

section
open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step14 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k : ℕ) (r p : ℕ → F ⊗[K] A), Function.Injective r → Function.Injective p →
    (∀ u v : ℕ, r u ≠ p v) →
    (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ r l = g i) →
    (∀ l : ℕ, ∃ i : ℤ, i ≠ 0 ∧ p l = g i) →
    ∀ f : (Fin k → Fin n) → F ⊗[K] A,
    D k = Submodule.span F (Set.range f) →
    (∀ w : Fin k → Fin n,
      f w = (List.ofFn (fun t : Fin k => r ((t.val + 1) * n + (w t).val))).prod ∧
      Function.Injective (fun t : Fin k => (t.val + 1) * n + (w t).val)) →
    (∀ (w : Fin k → Fin n) (m : ℕ),
      Submodule.span F {f w} * D (m + k) ≤
        (Submodule.span F {f w * (List.ofFn (fun v : Fin m => p v.val)).prod} * D k) ⊔
          D (m + 2 * k - 1)) →
    ∀ m : ℕ, D (m + 2 * k) ≤
      (D k * Submodule.span F {(List.ofFn (fun v : Fin m => p v.val)).prod} * D k) ⊔
        D (m + 2 * k - 1) := by
  intro K A _ _ _ _ n hn a _ _ F _ _ _ _ _ g _ D hD k r p _ _ _ _ _ f hspan _ hinc m
  have hsplit : D (m + 2 * k) = D k * D (m + k) := by
    rw [hD, hD, hD, ← pow_add, show m + 2 * k = k + (m + k) by omega]
  have hexpand : D k * D (m + k) =
      ⨆ w, Submodule.span F {f w} * D (m + k) := by
    rw [hspan, Submodule.span_range_eq_iSup, Submodule.iSup_mul]
  rw [hsplit, hexpand]
  refine iSup_le fun w => (hinc w m).trans (sup_le_sup ?_ le_rfl)
  apply mul_le_mul_left
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  have hw : f w ∈ D k := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self w)
  exact Submodule.mul_mem_mul hw (Submodule.mem_span_singleton_self _)
end

section
namespace LaleAux.genericProductsLinearIndependent_step15
open Filter

/-- A nonnegative integer sequence with an affine upper bound has logarithmic
    growth exponent at most one. -/
theorem log_limsup_bound (f : ℕ → ℕ) (b c : ℕ) (hf : ∀ m, f m ≤ b + m * c) :
    limsup (fun m : ℕ => ((Real.log (f m : ℝ) / Real.log (m : ℝ) : ℝ) : EReal)) atTop ≤ 1 := by
  let C : ℝ := ↑(b + c + 1)
  have hC : 1 ≤ C := by dsimp [C]; norm_cast; omega
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun m : ℕ => ((Real.log C / Real.log (m : ℝ) + 1 : ℝ) : EReal))
      atTop (nhds 1) := by
    have h := (ht.const_div_atTop (Real.log C)).add_const (1 : ℝ)
    simpa using (EReal.tendsto_coe.mpr h)
  refine le_trans (Filter.limsup_le_limsup (v := fun m : ℕ =>
    ((Real.log C / Real.log (m : ℝ) + 1 : ℝ) : EReal)) ?_) hlim.limsup_eq.le
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with m hm
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hp := Real.log_pos hm'
  apply EReal.coe_le_coe_iff.mpr
  have hb : Real.log (f m : ℝ) ≤ Real.log (C * m) := by
    by_cases h0 : f m = 0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hC hm'.le)
    apply Real.log_le_log (by positivity)
    dsimp [C]
    norm_cast
    exact (hf m).trans (by nlinarith)
  rw [Real.log_mul (by linarith : C ≠ 0) (by linarith : (m : ℝ) ≠ 0)] at hb
  have h := div_le_div_of_nonneg_right hb hp.le
  rwa [add_div, div_self hp.ne'] at h
end LaleAux.genericProductsLinearIndependent_step15

namespace LaleAux.genericProductsLinearIndependent_step15
open scoped Pointwise
open Module

variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

/-- A power of the generating space is spanned by the corresponding words. -/
theorem power_span {n : ℕ} (a : Fin n → R) (V : Submodule F R)
    (hV : V = Submodule.span F (Set.range a)) (d : ℕ) :
    ∃ f : (Fin d → Fin n) → R, V ^ d = Submodule.span F (Set.range f) := by
  exact ⟨_, LaleAux.genericProductsLinearIndependent_step3.block_power V
    (fun _ : Fin d => a) (fun _ => hV)⟩

/-- The two outer factors have fixed spanning sets; changing the middle
    element does not change the number of spanning products. -/
theorem sandwich_span {ι : Type*} (f : ι → R) (W : Submodule F R)
    (hf : W = Submodule.span F (Set.range f)) (x : R) :
    W * Submodule.span F {x} * W =
      Submodule.span F (Set.range (fun q : ι × ι => f q.1 * x * f q.2)) := by
  rw [hf, Submodule.span_mul_span, Submodule.span_mul_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, _, hx, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨(i, j), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨i, rfl⟩, x, rfl, rfl⟩, _, ⟨j, rfl⟩, rfl⟩

/-- The inclusion bounds the increase in dimension by the number of
    ordered pairs of spanning vectors. -/
theorem rank_step {ι : Type*} [Fintype ι] (f : ι → R) (W : Submodule F R)
    (hf : W = Submodule.span F (Set.range f)) (x : R)
    (U T : Submodule F R) (hT : FiniteDimensional F T)
    (h : U ≤ (W * Submodule.span F {x} * W) ⊔ T) :
    finrank F U ≤ Fintype.card (ι × ι) + finrank F T := by
  let g : ι × ι → R := fun q => f q.1 * x * f q.2
  let B := Submodule.span F (Set.range g)
  have hB : FiniteDimensional F B := FiniteDimensional.span_of_finite F (Set.finite_range g)
  rw [sandwich_span f W hf x] at h
  have hr : finrank F B ≤ Fintype.card (ι × ι) := finrank_range_le_card g
  have h' := Submodule.finrank_sup_add_finrank_inf_eq B T
  exact (Submodule.finrank_mono h).trans (show finrank F (B ⊔ T : Submodule F R) ≤ _ by omega)
end LaleAux.genericProductsLinearIndependent_step15

namespace LaleAux.genericProductsLinearIndependent_step15
open scoped Pointwise
open Module GelfandKirillov

variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

/-- A finite-dimensional subspace is in one term of an exhaustive
    increasing sequence of subspaces. -/
theorem finite_le_term (D : ℕ → Submodule F R) (hm : Monotone D)
    (htop : (⨆ d, D d) = ⊤) (U : Submodule F R) (hU : FiniteDimensional F U) :
    ∃ r : ℕ, U ≤ D r := by
  have hc := (Submodule.fg_iff_compact U).mp (Module.Finite.iff_fg.mp hU)
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := hc (Set.range D) (⨆ d, D d) (Set.range_nonempty D)
    hm.directed_le.directedOn_range isLUB_iSup (by rw [htop]; exact le_top)
  exact ⟨r, hr⟩

/-- If `U` lies in degree `r`, the sum through degree `m` used for its
    growth lies in degree `r * m` (or any higher degree). -/
theorem growth_le_term (V : Submodule F R) (h1 : 1 ≤ V)
    (U : {W : Submodule F R // FiniteDimensional F W}) (r : ℕ) (hr : U.val ≤ V ^ r)
    (m d : ℕ) (hd : r * m ≤ d) (hfin : FiniteDimensional F (V ^ d : Submodule F R)) :
    growth F R U m ≤ finrank F (V ^ d : Submodule F R) := by
  apply Submodule.finrank_mono
  apply iSup_le
  intro i
  calc
    U.val ^ (i : ℕ) ≤ (V ^ r) ^ (i : ℕ) := pow_le_pow_left' hr _
    _ = V ^ (r * i.val) := (pow_mul V r i.val).symm
    _ ≤ V ^ d := pow_le_pow_right' h1 ((Nat.mul_le_mul_left r (Nat.le_of_lt_succ i.isLt)).trans hd)

/-- Iterate the recurrence starting in degree `2*k`. -/
theorem rank_affine {n : ℕ} (a : Fin n → R) (D : ℕ → Submodule F R)
    (hD : ∀ d, D d = Submodule.span F (Set.range a) ^ d)
    (k : ℕ) (P : ℕ → R)
    (h : ∀ m, D (m + 2 * k) ≤ (D k * Submodule.span F {P m} * D k) ⊔ D (m + 2 * k - 1)) :
    ∃ b c : ℕ, ∀ m : ℕ, finrank F (D (m + 2 * k)) ≤ b + m * c := by
  have hspan (d : ℕ) : ∃ f : (Fin d → Fin n) → R, D d = Submodule.span F (Set.range f) := by
    rw [hD]
    exact power_span a _ rfl d
  have hfin (d : ℕ) : FiniteDimensional F (D d) := by
    obtain ⟨f, hf⟩ := hspan d
    rw [hf]
    exact FiniteDimensional.span_of_finite F (Set.finite_range f)
  obtain ⟨f, hf⟩ := hspan k
  let ι := Fin k → Fin n
  refine ⟨finrank F (D (2 * k)), Fintype.card (ι × ι), ?_⟩
  intro m
  induction m with
  | zero => rw [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
    have hs := h (m + 1)
    rw [show m + 1 + 2 * k - 1 = m + 2 * k by omega] at hs
    have ht := rank_step f (D k) hf (P (m+1)) _ _ (hfin _) hs
    rw [Nat.succ_mul m]
    exact ht.trans (by rw [← Nat.add_assoc, Nat.add_comm _ (Fintype.card (ι × ι))]; exact Nat.add_le_add_left ih _)
end LaleAux.genericProductsLinearIndependent_step15

namespace LaleAux.genericProductsLinearIndependent_step15
open scoped Pointwise
open Module GelfandKirillov

/-- The fixed-width inclusion implies linear growth for every finite-dimensional
    subspace, hence the bound on the supremum defining GK dimension. -/
theorem gk_bound {F R : Type*} [Field F] [Ring R] [Algebra F R]
    {n : ℕ} (a : Fin n → R) (D : ℕ → Submodule F R)
    (hD : ∀ d, D d = Submodule.span F (Set.range a) ^ d)
    (h1 : (1 : Submodule F R) ≤ Submodule.span F (Set.range a))
    (htop : (⨆ d, D d) = ⊤) (k : ℕ) (P : ℕ → R)
    (h : ∀ m, D (m + 2 * k) ≤ (D k * Submodule.span F {P m} * D k) ⊔ D (m + 2 * k - 1)) :
    gkDim F R ≤ 1 := by
  let V := Submodule.span F (Set.range a)
  have hm : Monotone D := by
    intro i j hij
    rw [hD, hD]
    exact pow_le_pow_right' h1 hij
  have hfin (d : ℕ) : FiniteDimensional F (V ^ d : Submodule F R) := by
    obtain ⟨f, hf⟩ := power_span a V rfl d
    rw [hf]
    exact FiniteDimensional.span_of_finite F (Set.finite_range f)
  obtain ⟨b, c, hb⟩ := rank_affine a D hD k P h
  apply iSup_le
  intro U
  obtain ⟨r, hr⟩ := finite_le_term D hm htop U.val U.property
  rw [hD] at hr
  apply log_limsup_bound (growth F R U) b (r * c)
  intro m
  have ht := hb (r * m)
  rw [hD] at ht
  refine (growth_le_term V h1 U r hr m (r * m + 2 * k) (Nat.le_add_right _ _) (hfin _)).trans ?_
  rw [show r * m * c = m * (r * c) by ac_rfl] at ht
  exact ht
end LaleAux.genericProductsLinearIndependent_step15

namespace LaleAux.genericProductsLinearIndependent_step15
open scoped Pointwise TensorProduct

/-- The span of all powers is closed under multiplication when the powers
    form an increasing sequence. -/
theorem mul_mem_powers {F R : Type*} [Field F] [Ring R] [Algebra F R]
    (V : Submodule F R) (h1 : 1 ≤ V) (x y : R)
    (hx : x ∈ ⨆ d : ℕ, V ^ d) (hy : y ∈ ⨆ d : ℕ, V ^ d) :
    x * y ∈ ⨆ d : ℕ, V ^ d := by
  have hm : Monotone (fun d : ℕ => V ^ d) := fun _ _ hij => pow_le_pow_right' h1 hij
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp hx
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ hm.directed_le).mp hy
  refine (Submodule.mem_iSup_of_directed _ hm.directed_le).mpr ⟨i + j, ?_⟩
  rw [pow_add]
  exact Submodule.mul_mem_mul hi hj

/-- The original generators still generate after extension of the field:
    their increasing powers exhaust the tensor product. -/
theorem tensor_powers {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (F : Type*) [Field F] [Algebra K F] {n : ℕ} (a : Fin n → A)
    (j₀ : Fin n) (ha : a j₀ = 1) (hgen : Algebra.adjoin K (Set.range a) = ⊤)
    (V : Submodule F (F ⊗[K] A))
    (hV : V = Submodule.span F (Set.range (fun j => (1 : F) ⊗ₜ[K] a j))) :
    1 ≤ V ∧ (⨆ d : ℕ, V ^ d) = ⊤ := by
  have hbase (j : Fin n) : (1 : F) ⊗ₜ[K] a j ∈ V := by
    rw [hV]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hone : (1 : F ⊗[K] A) ∈ V := by
    rw [Algebra.TensorProduct.one_def, ← ha]
    exact hbase j₀
  have h1 : 1 ≤ V := Submodule.one_le.mpr hone
  refine ⟨h1, ?_⟩
  let Q : Submodule F (F ⊗[K] A) := ⨆ d : ℕ, V ^ d
  have hle : V ≤ Q := by
    simpa only [pow_one] using (le_iSup (fun d : ℕ => V ^ d) 1)
  have hA (x : A) : (1 : F) ⊗ₜ[K] x ∈ Q := by
    have hx : x ∈ Algebra.adjoin K (Set.range a) := by rw [hgen]; exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hle (hbase j)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      simpa only [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        using Q.smul_mem (algebraMap K F r) (hle hone)
    | add x y _ _ hx hy =>
      rw [TensorProduct.tmul_add]
      exact Q.add_mem hx hy
    | mul x y _ _ hx hy =>
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, one_mul] using
        mul_mem_powers V h1 _ _ hx hy
  apply top_unique
  intro z hz
  clear hz
  change z ∈ Q
  induction z using TensorProduct.induction_on with
  | zero => exact Q.zero_mem
  | tmul c x =>
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using Q.smul_mem c (hA x)
  | add x y hx hy => exact Q.add_mem hx hy
end LaleAux.genericProductsLinearIndependent_step15

open scoped BigOperators Pointwise TensorProduct

theorem genericProductsLinearIndependent_step15 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ∀ (D : ℕ → Submodule F (F ⊗[K] A)),
    (∀ d : ℕ, D d = (Submodule.span F (Set.range (fun j : Fin n => (1 : F) ⊗ₜ[K] a j))) ^ d) →
    ∀ (k : ℕ) (p : ℕ → F ⊗[K] A),
    (∀ m : ℕ, D (m + 2 * k) ≤
      (D k * Submodule.span F {(List.ofFn (fun v : Fin m => p v.val)).prod} * D k) ⊔
        D (m + 2 * k - 1)) →
    GelfandKirillov.gkDim F (F ⊗[K] A) ≤ 1 := by
  intro K A _ _ _ _ n hn a ha hgen F _ _ _ _ _ g _ D hD k p h
  let v : Fin n → F ⊗[K] A := fun j => (1 : F) ⊗ₜ[K] a j
  let V := Submodule.span F (Set.range v)
  obtain ⟨h1, htop⟩ := LaleAux.genericProductsLinearIndependent_step15.tensor_powers
    F a ⟨0, hn⟩ ha hgen V rfl
  have hex : (⨆ d, D d) = ⊤ := by
    rw [show D = fun d : ℕ => V ^ d from funext hD]
    exact htop
  exact LaleAux.genericProductsLinearIndependent_step15.gk_bound v D hD h1 hex k
    (fun m => (List.ofFn (fun j : Fin m => p j.val)).prod) h
end

section
namespace LaleAux.genericProductsLinearIndependent_step16
open scoped TensorProduct Pointwise
open GelfandKirillov

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  (F : Type*) [Field F] [Algebra K F]

/-- Scalar extension commutes with forming the space of words through degree `m`. -/
theorem baseChange_words (V : Submodule K A) (m : ℕ) :
    (⨆ i : Fin (m + 1), V ^ (i : ℕ)).baseChange F =
      ⨆ i : Fin (m + 1), V.baseChange F ^ (i : ℕ) := by
  let j : A →ₐ[K] F ⊗[K] A := Algebra.TensorProduct.includeRight
  have hspan (s : Set A) :
      (Submodule.span K s).baseChange F = Submodule.span F (j '' s) := by
    rw [Submodule.baseChange_span]
    rfl
  have h (s : Set A) :
      (⨆ i : Fin (m + 1), Submodule.span K s ^ (i : ℕ)).baseChange F =
        ⨆ i : Fin (m + 1), (Submodule.span K s).baseChange F ^ (i : ℕ) := by
    simp only [Submodule.span_pow, ← Submodule.span_iUnion, hspan, Set.image_iUnion,
      Set.image_pow]
  simpa only [Submodule.span_eq] using h V

/-- Field extension does not change the dimension of a subspace. -/
theorem finrank_baseChange (V : Submodule K A) :
    Module.finrank F (V.baseChange F) = Module.finrank K V := by
  rw [← (Submodule.toBaseChange.toLinearEquiv F V).finrank_eq, Module.finrank_baseChange]

theorem finite_baseChange (V : Submodule K A) (hV : FiniteDimensional K V) :
    FiniteDimensional F (V.baseChange F) := by
  exact Module.Finite.of_surjective (V.toBaseChange F) (V.toBaseChange_surjective F)

/-- Every growth function for `A` also occurs in the scalar extension. -/
theorem growth_baseChange (V : {W : Submodule K A // FiniteDimensional K W}) :
    growth F (F ⊗[K] A) ⟨V.val.baseChange F, finite_baseChange F V.val V.property⟩ =
      growth K A V := by
  funext m
  simp only [growth]
  rw [← baseChange_words F V.val m, finrank_baseChange]

/-- The supremum defining GK dimension can only increase upon extending scalars. -/
theorem gkDim_le_baseChange : gkDim K A ≤ gkDim F (F ⊗[K] A) := by
  unfold gkDim
  refine iSup_le fun V => ?_
  refine le_iSup_of_le ⟨V.val.baseChange F, finite_baseChange F V.val V.property⟩ ?_
  rw [growth_baseChange F V]
end LaleAux.genericProductsLinearIndependent_step16

open scoped BigOperators TensorProduct

theorem genericProductsLinearIndependent_step16 : ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    ((¬ LinearIndependent F (fun q : ℕ × ℕ =>
      ((List.range q.1).map (fun i : ℕ => g ((i : ℤ) + 1))).prod *
      ((List.range q.2).reverse.map (fun i : ℕ => g (-((i : ℤ) + 1)))).prod)) →
      GelfandKirillov.gkDim F (F ⊗[K] A) ≤ 1) →
    LinearIndependent F (fun q : ℕ × ℕ =>
      ((List.range q.1).map (fun i : ℕ => g ((i : ℤ) + 1))).prod *
      ((List.range q.2).reverse.map (fun i : ℕ => g (-((i : ℤ) + 1)))).prod) := by
  intro K A _ _ _ hGK n hn a _ _ F _ _ _ _ _ g _ hdep
  by_contra h
  have hbase := LaleAux.genericProductsLinearIndependent_step16.gkDim_le_baseChange (K := K) (A := A) F
  have h21 : (2 : EReal) ≤ 1 := (hGK.trans hbase).trans (hdep h)
  norm_num at h21
end


open scoped BigOperators TensorProduct

theorem genericProductsLinearIndependent :
    ∀ (K A : Type*) [Field K] [Ring A] [Algebra K A],
    2 ≤ GelfandKirillov.gkDim K A →
    ∀ (n : ℕ) (hn : 0 < n) (a : Fin n → A),
    a ⟨0, hn⟩ = 1 → Algebra.adjoin K (Set.range a) = ⊤ →
    ∀ (F : Type*) [Field F] [Algebra K F]
      [Algebra (MvPolynomial (ℤ × Fin n) K) F]
      [IsScalarTower K (MvPolynomial (ℤ × Fin n) K) F]
      [IsFractionRing (MvPolynomial (ℤ × Fin n) K) F],
    ∀ (g : ℤ → F ⊗[K] A),
    (∀ i : ℤ, g i = ∑ j : Fin n,
      (algebraMap (MvPolynomial (ℤ × Fin n) K) F (MvPolynomial.X (i, j))) ⊗ₜ[K] a j) →
    LinearIndependent F (fun q : ℕ × ℕ =>
      ((List.range q.1).map (fun i : ℕ => g ((i : ℤ) + 1))).prod *
      ((List.range q.2).reverse.map (fun i : ℕ => g (-((i : ℤ) + 1)))).prod) := by
  intro K A _ _ _ hdim n hn a ha hgen F _ _ _ _ _ g hg
  apply genericProductsLinearIndependent_step16 K A hdim n hn a ha hgen F g hg
  intro hdep
  obtain ⟨k, _, hinc⟩ := genericProductsLinearIndependent_step1 K A hdim n hn a ha hgen F g hg hdep
  have h2 := genericProductsLinearIndependent_step2 K A hdim n hn a ha hgen F g hg _ (fun d => rfl)
  have h3 := genericProductsLinearIndependent_step3 K A hdim n hn a ha hgen F g hg _ (fun d => rfl)
  obtain ⟨r, p, hr, hp, hrp, hrg, hpg, f, hf, hw⟩ :=
    genericProductsLinearIndependent_step12 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) h2 k
      (fun x hx hxg hspan => h3 x hx hxg hspan k)
  apply genericProductsLinearIndependent_step15 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k p
  apply genericProductsLinearIndependent_step14 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k r p hr hp hrp hrg hpg f hf hw
  refine genericProductsLinearIndependent_step13 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k ?_ r p hr hp hrp hrg hpg f hf hw
  intro s hs hsg S hS
  refine genericProductsLinearIndependent_step11 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k s hs hsg S hS ?_ ?_ ?_
  · exact genericProductsLinearIndependent_step4 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k s hs hsg S hS
  · exact genericProductsLinearIndependent_step6 K A hdim n hn a ha hgen F g hg k s hs hsg
  intro m q hq hqg hsq P hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine genericProductsLinearIndependent_step5 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k s hs hsg S hS m (fun i => q (Fin.castAdd n i)) ?_ ?_ ?_ P hP
    · exact hq.comp (Fin.castAdd_injective m n)
    · exact fun i => hqg (Fin.castAdd n i)
    · exact fun u v => hsq u (Fin.castAdd n v)
  · apply genericProductsLinearIndependent_step8 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k s hs hsg S hS m q hq hqg hsq P hP
    apply genericProductsLinearIndependent_step7 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k m q hq hqg
    have reindex (X : Type _) : ∀ (d : ℕ) (x y : Fin d → X), Function.Injective x →
        Function.Injective y → ∃ e : X ≃ X, ∀ i, e (x i) = y i := by
      have dec : DecidableEq X := Classical.typeDecidableEq X
      refine Nat.rec ?_ ?_
      · exact fun _ _ _ _ => ⟨Equiv.refl X, fun i => Fin.elim0 i⟩
      intro d ih x y hx hy
      obtain ⟨e, he⟩ := ih (fun i => x i.succ) (fun i => y i.succ)
        (hx.comp (Fin.succ_injective d)) (hy.comp (Fin.succ_injective d))
      refine ⟨e.trans (Equiv.swap (e (x 0)) (y 0)), ?_⟩
      refine Fin.cases (Equiv.swap_apply_left _ _) ?_
      intro i
      have h₁ : e (x i.succ) ≠ e (x 0) := fun h => Fin.succ_ne_zero i (hx (e.injective h))
      have h₂ : e (x i.succ) ≠ y 0 := fun h => Fin.succ_ne_zero i (hy ((he i).symm.trans h))
      exact (Equiv.swap_apply_of_ne_of_ne h₁ h₂).trans (he i)
    obtain ⟨e, he⟩ := reindex {z : F ⊗[K] A // ∃ i : ℤ, i ≠ 0 ∧ z = g i} n
      (fun j => ⟨r (0 * n + j.val), hrg _⟩) (fun j => ⟨q (Fin.natAdd m j), hqg _⟩)
      (fun i j h => Fin.ext (Nat.add_left_cancel (hr (congrArg Subtype.val h))))
      (fun i j h => Fin.natAdd_injective n m (hq (congrArg Subtype.val h)))
    have hblock := h2 (fun i => (e ⟨r i, hrg i⟩).val)
      (fun i j h => hr (congrArg Subtype.val (e.injective (Subtype.ext h))))
      (fun i => (e ⟨r i, hrg i⟩).property) 0
    exact hblock.trans (congrArg (fun b : Fin n → F ⊗[K] A => Submodule.span F (Set.range b))
      (funext fun j => congrArg Subtype.val (he j)))
  · exact genericProductsLinearIndependent_step9 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k (hinc _ (fun d => rfl)) s hs hsg S hS m q hq hqg hsq P hP
  · exact genericProductsLinearIndependent_step10 K A hdim n hn a ha hgen F g hg _ (fun d => rfl) k s hs hsg S hS m q hq hqg hsq P hP

#print axioms genericProductSubspaceInclusion
#print axioms genericProductsLinearIndependent
