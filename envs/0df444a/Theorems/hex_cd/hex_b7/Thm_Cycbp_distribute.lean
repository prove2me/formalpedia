-- Prove2me | Theorems.hex_cd.hex_b7.Thm_Cycbp_distribute
-- name    : Cycbp.distribute
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:34:02.411975+00:00
-- url     : https://prove2.me/theorems/cdb73146-5c92-5fbb-9d3b-d7176310a902
-- title:
--   Distributing two kinds of items into $T$ groups of bounded size
-- statement:
--   Let $B$, $T$, $\alpha$, $\beta$ be natural numbers with $\alpha + \beta \le T B$. Then there are sequences $a, c : \mathbb N \to \mathbb N$ such that
--
--   $$
--   a_j + c_j \le B \ \text{ for all } j < T, \qquad \sum_{j=0}^{T-1} a_j = \alpha, \qquad \sum_{j=0}^{T-1} c_j = \beta .
--   $$
--
--   That is, $\alpha$ copies of one item and $\beta$ copies of another can be dealt into $T$ groups, each holding at most $B$ items. In the analysis of the $C_k$-process on a path, this is used to split a representation $\alpha(k-2) + \beta k$ into $T = (k-1)^{i-2}$ groups, each of which leaves an element of the set $S_2$ of round-two differences. This is a step in the analysis of the $C_k$-process started from a path, which culminates in the formula $\tau_k(P_n) = \lceil \log_{k-1}(n + k^2 - 4k + 2)\rceil$ for odd $k \ge 5$ and $n \ge 2k-2$, the value appearing in the odd case of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

theorem distribute (B : ℕ) : ∀ T α β : ℕ, α + β ≤ T * B →
    ∃ a c : ℕ → ℕ, (∀ j, j < T → a j + c j ≤ B) ∧
      ∑ j ∈ Finset.range T, a j = α ∧ ∑ j ∈ Finset.range T, c j = β := by sorry

end Cycbp
