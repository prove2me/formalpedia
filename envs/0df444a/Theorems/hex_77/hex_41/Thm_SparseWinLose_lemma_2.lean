-- Prove2me | Theorems.hex_77.hex_41.Thm_SparseWinLose_lemma_2
-- name    : SparseWinLose.lemma_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:36:52.435582+00:00
-- url     : https://prove2.me/theorems/77414621-d203-522f-b456-ad44cabbbdae
-- title:
--   Lemma 2: every index has probability at least $1/(2KN)$
-- statement:
--   Setting (the Analysis of the proof of Theorem 2): $G$ is a two-action polymatrix game in the class of Definition 5.1 with $2n$ players, $n\ge1$ on each side of its bipartition (no sub-game between two players of the same side); $(A,B)$ is the constructed $(3n+2)\times(3n+2)$ game with $K=8$, $N=2n+2$; $\delta<1/2$, $\varepsilon=\delta/(3KN)$; $(x,y)$ is an $\varepsilon$-WSNE of $(A,B)$.
--
--   Then $x_i\ge 1/(2KN)$ and $y_i\ge1/(2KN)$ for every index $i\in[N]$, where $x_i=x_{i0}+x_{i1}$ for a primary index $i<n$ and $x_i$ is the probability of the secondary action with index $i$ otherwise.
--
--   Differences from the source:
--   - reading: the Analysis paragraph's standing assumptions and "G has 2n players, n on each side" (w.l.o.g.) → binders: $G$ restricted on $\mathrm{Fin}\,n\oplus\mathrm{Fin}\,n$ with no same-side sub-games, $\delta<1/2$, $\varepsilon=\delta/(3\cdot8\cdot(2n+2))$, $(x,y)$ an $\varepsilon$-WSNE of the constructed game; reason: the lemma is stated inside the proof of Theorem 2 under these assumptions
--   - reading: "1/2KN" → $1/(2KN)$ with $K=8$, $N=2n+2$; reason: standard reading; the proof uses $1/(2KN)$ (p. 28, PDF 30)
--   - reading: "G has 2n players, with n players on each side" → $0<n$; reason: the input polymatrix game has players, and the padding of footnote 3 (p. 12, PDF 14) then gives each side at least one player; at $n=0$ (no players) the construction degenerates: $N=2$, the condition $\mathrm{mod}(j-i,N)=n+2=2$ never holds, $B=0$, and $x=e_1$, $y=e_0$ is an exact equilibrium with $y_1=0$
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Lemma 2, p. 14 (PDF 16)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game

set_option autoImplicit false

namespace SparseWinLose

/-- **Lemma 2** (arXiv:2602.18380v2, Lemma 2, p. 14 (PDF 16)): "x_i, y_i ≥ 1/2KN for all i ∈ [N]."

Setting (proof of Theorem 2, pp. 12–14 (PDF 14–16)): `G` is a polymatrix game of the class of
Definition 5.1 with `2n` players, `n` on each side of its bipartition (left `inl i`, right `inr j`;
no sub-game between two players of the same side); `(A, B) = (gameA n G, gameB n G)` is the
constructed `(3n+2) × (3n+2)` game with `K = 8`, `N = 2n + 2`; `δ < 1/2`, `ε = δ/(3KN)`, and `(x, y)`
is an ε-WSNE of `(A, B)`. Then every index `i ∈ [N]` has probability at least `1/(2KN)` under `x`
and under `y` (`x_i = x_{i0} + x_{i1}` for a primary index, the secondary action's probability
otherwise).

**Formalization Note** `K = 8` and `N = 2n + 2` are written out; "1/2KN" is `1/(2KN)`. The
standing assumptions of the Analysis paragraph (p. 14) are binders. `0 < n`: the input polymatrix
game has players, so after the paper's padding of the smaller side (footnote 3, p. 12) each side
has `n ≥ 1` players. At `n = 0` the lemma fails: `N = 2` and `mod(j − i, 2) = n + 2 = 2` never
holds, so `B = 0`, the column player is indifferent, and `x = e_1`, `y = e_0` is an exact
equilibrium with `y_1 = 0`. -/
theorem lemma_2 (n : ℕ) (hn : 0 < n) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0)
    (δ ε : ℝ) (hδ : δ < 1 / 2) (hε : ε = δ / (3 * 8 * (2 * (n : ℝ) + 2)))
    (x y : Fin (3 * n + 2) → ℝ) (hxy : IsEpsWSNE ε (Thm2.gameA n G) (Thm2.gameB n G) x y) :
    ∀ i : ℕ, i < 2 * n + 2 →
      1 / (2 * 8 * (2 * (n : ℝ) + 2)) ≤ Thm2.idxProb n x i ∧
        1 / (2 * 8 * (2 * (n : ℝ) + 2)) ≤ Thm2.idxProb n y i := by sorry

end SparseWinLose
