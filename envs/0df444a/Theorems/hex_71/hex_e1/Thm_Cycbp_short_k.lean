-- Prove2me | Theorems.hex_71.hex_e1.Thm_Cycbp_short_k
-- name    : Cycbp.short_k
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:07:41.331168+00:00
-- url     : https://prove2.me/theorems/71e1b66e-9b3e-59e6-a496-75f55f1937f3
-- title:
--   Short paths, $d=k$: the ends of $P_{k+1}$ are adjacent after $(k+1)/2$ rounds
-- statement:
--   Let $k\ge5$ be odd. For $n\ge1$ let $P_n$ be the path graph on $\{0,1,\dots,n-1\}$ with edges $\{i,i+1\}$, and let $P_n^t$ be the graph obtained after $t$ rounds of the $C_k$-bootstrap process started from $P_n$ (so $P_n^0=P_n$). Then the two end vertices of $P_{k+1}$ are adjacent after $(k+1)/2$ rounds:
--
--   $$\{0,k\}\in E\big(P_{k+1}^{(k+1)/2}\big).$$
--
--   Here each round of the $C_k$-process adds every pair $uv$, $u\neq v$, joined by a path on exactly $k$ vertices in the current graph.
--
--   This is case (a) of the paper's lemma 'short paths' (obtained from the theorem 'a cycle with a vertex attached'), which feeds the 'far pairs' theorem; the Lean development states the latter in the form used by the upper bound in Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_fc.hex_47.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem short_k (hk5 : 5 ≤ k) (hko : k % 2 = 1) :
    (PP k (k + 1) ((k + 1) / 2)).Adj ⟨0, by omega⟩ ⟨k, by omega⟩ := by sorry

end Cycbp
