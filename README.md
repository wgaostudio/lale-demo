# lale demo

The published demo for [lale](https://github.com/wgaostudio/lale), which helps you find
the gaps in the proofs of your Overleaf paper before you submit, by checking each step in Lean 4. Live at
**https://wgaostudio.github.io/lale-demo/**.

It is written for someone about to submit a proof-heavy paper. It has a one-minute video, the
gap lale caught in one lemma, with each of the 15 proved steps around it (as the proof argues it, as
lale stated it in Lean, and as that Lean reads in English), and how to install it. The page needs no
server and no install.

- `index.html` is generated. Edit `tools/template.html` or `data/run.json`, then run `npm install`
  and `npm run build`. The math is rendered at build time.
- `privacy.html` is lale's privacy policy, which the Chrome Web Store listing links to.
- `lean/lemmas.lean` is the complete Lean proof of both lemmas, as lale accepted it.
- `lale-v3.mp4` is the video, and `poster.jpg` a frame from it.
- `preview.png` is a 1200×630 screenshot of `tools/preview.html`.

## The example

The lemmas are Lemmas 1 and 2 of A. Smoktunowicz, *There are no graded domains with GK dimension
strictly between 2 and 3*, Invent. Math. **164** (2006), 635–640,
[doi:10.1007/s00222-005-0489-1](https://doi.org/10.1007/s00222-005-0489-1). The paper itself is
Springer's and is not included. The step descriptions are lale's summaries, and the lemma is
restated in our own words. The author and publisher are not involved in lale.

The text checked was a retyped copy. Two passages in its proof of Lemma 1 were revised before
that lemma passed; Lemma 2's proof was checked as written, with cross-references added. The Lean
statements were rated "likely faithful" by lale and have not been reviewed by a specialist. The run
used GPT-6.3 Astra as the step prover, was resumed several times, and lale was fixed along the way.

Licensed MIT, as part of the main project. KaTeX's styles and fonts in `katex/` keep their own
license.
