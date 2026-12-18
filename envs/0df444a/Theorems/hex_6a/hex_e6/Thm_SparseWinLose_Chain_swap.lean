-- Prove2me | Theorems.hex_6a.hex_e6.Thm_SparseWinLose_Chain_swap
-- name    : SparseWinLose.Chain.swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:01:47.090762+00:00
-- url     : https://prove2.me/theorems/6ae67fea-5956-5e3e-8821-5a73166bfb7e
-- title:
--   Swapping the players is a reduction
-- statement:
--   Exchanging the roles of the two players is a polynomial-time reduction between the game classes $\mathrm{Gm}(p,q)$ and $\mathrm{Gm}(q,p)$.
--
--   For side patterns $p,q$ and any approximation function $\varepsilon$, finding an $\varepsilon$-WSNE of a game $(A,B)$ with $p(A)$ and $q(B^{\top})$ reduces in polynomial time to finding an $\varepsilon$-WSNE of a game in the swapped class. The reduction maps $(A,B)$ to $(B^{\top},A^{\top})$ and an equilibrium $(x',y')$ of the new game back to $(y',x')$.
--
--   The reduction of Theorem 6 simulates the row player's matrix $A$ and the column player's matrix $B^{\top}$ in turn. This lemma lets each simulation be written once, for the row player, and applied to the other player after a swap.
--
--   **Formalization Note** $\mathrm{GameWSNE}$, $\mathrm{Gm}$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; reductions are `CardinalMatching.SearchReduces` (polynomial-time instance and answer maps).
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, proof of Theorem 6 (p. 20, PDF 22): the simulations are applied to A and to B^T

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem swap (p q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) (ε : ℕ → ℝ) :
    CardinalMatching.SearchReduces (GameWSNE (Gm p q) ε) (GameWSNE (Gm q p) ε) := by sorry

end SparseWinLose.Chain
