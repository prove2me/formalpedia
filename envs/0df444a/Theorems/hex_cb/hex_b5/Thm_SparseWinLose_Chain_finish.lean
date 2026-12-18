-- Prove2me | Theorems.hex_cb.hex_b5.Thm_SparseWinLose_Chain_finish
-- name    : SparseWinLose.Chain.finish
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:02:47.784367+00:00
-- url     : https://prove2.me/theorems/cbb5a72d-fbbc-5f1f-883e-beba6ef74d1d
-- title:
--   End of the simulation chain: 3-sparse win-lose games
-- statement:
--   For all integers $a\ge 1$ and $c\ge 0$ there is an exponent $c'$ such that the following holds. Finding an $\varepsilon_{a,c}$-WSNE ($\varepsilon_{a,c}(N)=1/(aN^c)$) of a game in the class $\mathrm{Gm}(\mathrm{Side}_4,\mathrm{Side}_4)$ reduces in polynomial time to finding a $1/N^{c'}$-WSNE of a $3$-sparse win-lose bimatrix game, where $N$ is the larger number of actions.
--
--   $\mathrm{Gm}(\mathrm{Side}_4,\mathrm{Side}_4)$ consists of games where both $A$ and $B^{\top}$ are $\{0,1\}$-valued and $3$-sparse with non-zero columns. Every such game is a $3$-sparse win-lose game, and for $N\ge 2$ one can take $c'=c+a$, since $aN^c\le N^{c+a}$. A $1\times 1$ game has a single profile, which is an exact equilibrium.
--
--   This is the final step of the chain of simulations in the proof of Theorem 6.
--
--   **Formalization Note** $\mathrm{SparseWinLoseWSNE}$ is `SparseWinLose.SparseWinLoseWSNE`; the chain notions are in `Definitions.Def_SparseWinLose_Chain`.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, proof of Theorem 6 (p. 20, PDF 22)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem finish (a c : ℕ) (ha : 0 < a) :
    ∃ c' : ℕ, CardinalMatching.SearchReduces (GameWSNE (Gm Side4 Side4) (epsF a c))
      (SparseWinLoseWSNE c') := by sorry

end SparseWinLose.Chain
