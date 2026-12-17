-- Prove2me | Theorems.hex_6e.hex_d1.Thm_SparseWinLose_lemma_4
-- name    : SparseWinLose.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:37:40.956526+00:00
-- url     : https://prove2.me/theorems/6ed10e67-f492-56dc-9c59-2778d151b461
-- title:
--   Lemma 4: the bit strategies form a $\delta$-WSNE of $G$
-- statement:
--   Setting (the Analysis of the proof of Theorem 2): $G$ is a two-action polymatrix game in the class of Definition 5.1 with $2n$ players, $n$ on each side of its bipartition (no sub-game between two players of the same side); $(A,B)$ is the constructed $(3n+2)\times(3n+2)$ game with $K=8$, $N=2n+2$; $\delta<1/2$, $\varepsilon=\delta/(3KN)$; $(x,y)$ is an $\varepsilon$-WSNE of $(A,B)$.
--
--   With $p_i=x_{i1}/x_i$ and $q_j=y_{j1}/y_j$, the profile in which left player $i$ plays action 1 with probability $p_i$ and right player $j$ plays action 1 with probability $q_j$ is a $\delta$-WSNE of the polymatrix game $G$.
--
--   Differences from the source:
--   - reading: the Analysis paragraph's standing assumptions and "G has 2n players, n on each side" (w.l.o.g.) → binders: $G$ restricted on $\mathrm{Fin}\,n\oplus\mathrm{Fin}\,n$ with no same-side sub-games, $\delta<1/2$, $\varepsilon=\delta/(3\cdot8\cdot(2n+2))$, $(x,y)$ an $\varepsilon$-WSNE of the constructed game; reason: the lemma is stated inside the proof of Theorem 2 under these assumptions
--   - encoding: $p_i$ arbitrary if $x_i=0$ → $p_i=x_{i1}/x_i$ with Lean's $x/0=0$; reason: Lemma 2 gives $x_i>0$ in this setting, so no instance changes
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 4, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 4** (arXiv:2602.18380v2, Lemma 4, p. 14 (PDF 16)): "(p, q) is a δ-WSNE of the
polymatrix game G."

Same setting as Lemma 2 (proof of Theorem 2, pp. 12–14 (PDF 14–16)): `G` in the class of
Definition 5.1 with `n` players on each side, `(gameA n G, gameB n G)` the constructed game with
`K = 8`, `N = 2n + 2`, `δ < 1/2`, `ε = δ/(3KN)`, `(x, y)` an ε-WSNE. With `p_i = x_{i1}/x_i` and
`q_j = y_{j1}/y_j`, the profile in which left player `i` plays action `1` with probability `p_i` and
right player `j` with probability `q_j` is a δ-WSNE of `G` (`IsPolyWSNE`).

**Formalization Note** `p_i` is "arbitrary if x_i = 0"; Lean's division gives `0` there, and
Lemma 2 shows `x_i > 0` in this setting. -/
theorem lemma_4 (n : ℕ) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0)
    (δ ε : ℝ) (hδ : δ < 1 / 2) (hε : ε = δ / (3 * 8 * (2 * (n : ℝ) + 2)))
    (x y : Fin (3 * n + 2) → ℝ) (hxy : IsEpsWSNE ε (Thm2.gameA n G) (Thm2.gameB n G) x y) :
    IsPolyWSNE δ G (Thm2.polyProfile n x y) := by sorry

end SparseWinLose
