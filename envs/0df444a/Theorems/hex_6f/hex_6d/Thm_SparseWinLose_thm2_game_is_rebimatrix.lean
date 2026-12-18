-- Prove2me | Theorems.hex_6f.hex_6d.Thm_SparseWinLose_thm2_game_is_rebimatrix
-- name    : SparseWinLose.thm2_game_is_rebimatrix
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:50:16.914729+00:00
-- url     : https://prove2.me/theorems/6f6d40fe-d7db-5373-a322-8b590775ae2f
-- title:
--   Theorem 2's game lies in the class of Definition 5.2
-- statement:
--   Let $n\ge1$ and let $G$ be a two-action polymatrix game with $n$ left players and $n$ right players that belongs to the restricted class of Definition 5.1:
--
--   1. all payoffs lie in $\{0,1,2\}$;
--   2. every sub-game matrix $A^{ij}$ is diagonal or anti-diagonal;
--   3. the interaction graph is bipartite;
--   4. every player has in-degree and out-degree at most two.
--
--   Assume moreover that there is no interaction between two left players or between two right players. Let $(A,B)$ be the $m\times m$ bimatrix game, $m=3n+2$, constructed from $G$ in the proof of Theorem 2, with $K=8$ and $N=2n+2$. Then $(A,B)$ lies in the class of Definition 5.2: $A$ and $B$ are $\{0,1,2,8\}$-valued and 3-sparse, and in both $A$ and $B^\top$
--
--   * every column either has one or two $1$s and is otherwise zero, or has exactly one $8$ and at most two entries from $\{1,2\}$;
--   * every row either has at most three entries from $\{1,2\}$, or has exactly two $8$s, and is otherwise zero.
--
--   This is the claim "It is easy to see that $(A,B)$ satisfies the assumptions of Definition 5.2" in the proof of Theorem 2. It makes the bimatrix game a valid instance of $\varepsilon$-ReBimatrix$(m)$.
--
--   **Formalization Note** The polymatrix players are `Fin n ⊕ Fin n` (left `inl`, right `inr`), and the game is `Thm2.gameA n G`, `Thm2.gameB n G`.
-- source:
--   arXiv:2602.18380v2, proof of Theorem 2, pp. 12-13 (PDF 14-15) (construction, Table 2) and Definition 5.2, p. 11 (PDF 13).

import Mathlib
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_13.hex_3b.Def_SparseWinLose_Thm2Game
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses

set_option autoImplicit false

namespace SparseWinLose
theorem thm2_game_is_rebimatrix (n : ℕ) (hn : 1 ≤ n) (G : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Fin 2 → Fin 2 → ℝ)
    (hG : IsRestricted G) (hL : ∀ i i' : Fin n, G (Sum.inl i) (Sum.inl i') = 0)
    (hR : ∀ j j' : Fin n, G (Sum.inr j) (Sum.inr j') = 0) :
    IsReBimatrixGame (Thm2.gameA n G) (Thm2.gameB n G) := by sorry
end SparseWinLose
