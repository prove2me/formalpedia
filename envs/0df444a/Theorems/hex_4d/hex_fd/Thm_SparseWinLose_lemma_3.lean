-- Prove2me | Theorems.hex_4d.hex_fd.Thm_SparseWinLose_lemma_3
-- name    : SparseWinLose.lemma_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:36:53.946486+00:00
-- url     : https://prove2.me/theorems/4dfdb3b8-18b0-5adc-8150-251fb26f383c
-- title:
--   Lemma 3: primary indices are played almost uniformly
-- statement:
--   Setting (the Analysis of the proof of Theorem 2): $G$ is a two-action polymatrix game in the class of Definition 5.1 with $2n$ players, $n$ on each side of its bipartition (no sub-game between two players of the same side); $(A,B)$ is the constructed $(3n+2)\times(3n+2)$ game with $K=8$, $N=2n+2$; $\delta<1/2$, $\varepsilon=\delta/(3KN)$; $(x,y)$ is an $\varepsilon$-WSNE of $(A,B)$.
--
--   Then $|x_i-x_j|\le\varepsilon/K$ and $|y_i-y_j|\le\varepsilon/K$ for all primary indices $i,j\in[n]$.
--
--   Differences from the source:
--   - reading: the Analysis paragraph's standing assumptions and "G has 2n players, n on each side" (w.l.o.g.) → binders: $G$ restricted on $\mathrm{Fin}\,n\oplus\mathrm{Fin}\,n$ with no same-side sub-games, $\delta<1/2$, $\varepsilon=\delta/(3\cdot8\cdot(2n+2))$, $(x,y)$ an $\varepsilon$-WSNE of the constructed game; reason: the lemma is stated inside the proof of Theorem 2 under these assumptions
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 3, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 3** (arXiv:2602.18380v2, Lemma 3, p. 14 (PDF 16)): "|x_i − x_j| ≤ ε/K and
|y_i − y_j| ≤ ε/K for all i, j ∈ [n]."

Same setting as Lemma 2 (proof of Theorem 2, pp. 12–14 (PDF 14–16)): `G` in the class of
Definition 5.1 with `n` players on each side, `(gameA n G, gameB n G)` the constructed game with
`K = 8`, `N = 2n + 2`, `δ < 1/2`, `ε = δ/(3KN)`, `(x, y)` an ε-WSNE. Then any two primary indices
`i, j < n` carry probabilities within `ε/K` of each other, for `x` and for `y`.

**Formalization Note** `K = 8` is written out. -/
theorem lemma_3 (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0)
    (δ ε : ℝ) (hδ : δ < 1 / 2) (hε : ε = δ / (3 * 8 * (2 * (n : ℝ) + 2)))
    (x y : Fin (3 * n + 2) → ℝ) (hxy : IsEpsWSNE ε (Thm2.gameA n G) (Thm2.gameB n G) x y) :
    ∀ i j : ℕ, i < n → j < n →
      |Thm2.idxProb n x i - Thm2.idxProb n x j| ≤ ε / 8 ∧
        |Thm2.idxProb n y i - Thm2.idxProb n y j| ≤ ε / 8 := by sorry

end SparseWinLose
