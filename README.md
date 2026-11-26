# Maximal orthogonal partial Latin squares: the first sizes above the bound, in Lean 4

A pair of orthogonal partial Latin squares of order $n$ fills the same cells in two grids. Both grids must be partial Latin squares, and the ordered symbol pairs must be distinct. The pair is *maximal* when no further cell can be filled. For order $n = 3s$, Donovan, Grannell and Yazıcı ([arXiv:2602.09908](https://arxiv.org/abs/2602.09908)) showed that a maximal pair has at least $3s^2$ filled cells.

This repository proves in Lean 4 with Mathlib what happens just above that bound.

## Results

| Lean theorem | Statement |
| --- | --- |
| `LatinGap.no_plus_one` | For $s \ge 2$, no maximal pair of order $3s$ has exactly $3s^2 + 1$ filled cells. |
| `LatinGap.classify_plus_two` | For $s \ge 3$, a maximal pair of order $3s$ with $3s^2 + 2$ filled cells splits into three full frequency blocks, with label frequencies $s - 1$, $s$ and $s + 1$, and every filled cell lies in one block. |
| `LatinGap.plus_two_of_full_blocks` | Conversely, three such full blocks form a maximal pair with $3s^2 + 2$ filled cells. |

A pair is encoded as a finite set of words $w : \mathrm{Fin}\,4 \to \mathrm{Fin}\,n$ (row, column and the two symbols). `Linear` says that two distinct words agree in at most one coordinate, which is exactly the Latin and orthogonality conditions. `Saturated` says that every potential word agrees with some existing word in two coordinates, which is maximality. The number of filled cells is the number of words. `freq D x` counts the words containing the label `x` (a coordinate and a value).

## Checking

Every proof depends only on `propext`, `Classical.choice` and `Quot.sound`.

```sh
lake exe cache get
lake build
lake comparator --config=comparator.json   # Lean 4.35+, needs bwrap
```

`Palomar/Challenge.lean` states the three theorems with the definitions copied verbatim from `LatinGap.lean`, importing only Mathlib. `lake comparator` checks that `Palomar/Solution.lean`, which imports the development, proves exactly those statements.

## Source and provenance

The results and proofs first appear in the [research note](https://github.com/Aafimalek/novel-discoveries/blob/main/orthogonal-latin-square-gap/paper/orthogonal-latin-square-gap.pdf), which also gives finite examples checked by a separate script. The proof uses the matching inequality and the three-coordinate decomposition lemma of Donovan, Grannell and Yazıcı ([arXiv:2602.09908](https://arxiv.org/abs/2602.09908)); their later preprint ([arXiv:2611.13961](https://arxiv.org/abs/2611.13961)) classifies the minimum pairs for large orders. Horak and Kim ([arXiv:2611.07117](https://arxiv.org/abs/2611.07117), §1) mention a manuscript in preparation by Horák, Meszka and Rosa on the spectrum of attainable sizes. The public sources searched did not yield an earlier proof of the statements above. The note has not been refereed.

The work is AI-assisted: the proofs, the Lean development and the note were produced with AI coding agents directed by the author. The Lean kernel checks every proof. Details are in `formalization.yaml`.

## Licence

MIT. See [LICENSE](LICENSE).
