-- Prove2me | Theorems.hex_8e.hex_96.Thm_Cycbp_short_odd
-- name    : Cycbp.short_odd
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:07:20.01259+00:00
-- url     : https://prove2.me/theorems/8e96f98e-ac9b-5feb-9c40-29feb82e4c21
-- title:
--   Short paths, odd length: the ends of $P_{d+1}$ are adjacent after 3 rounds for odd $d$, $k+2\le d\le 2k-4$
-- statement:
--   Let $k\ge7$ be odd and let $d$ be an odd natural number with $k+2\le d\le 2k-4$. For $n\ge1$ let $P_n$ be the path graph on $\{0,1,\dots,n-1\}$ with edges $\{i,i+1\}$, and let $P_n^t$ be the graph obtained after $t$ rounds of the $C_k$-bootstrap process started from $P_n$ (so $P_n^0=P_n$). Then the two end vertices of $P_{d+1}$ are adjacent after three rounds:
--
--   $$\{0,d\}\in E\big(P_{d+1}^{3}\big).$$
--
--   Here each round of the $C_k$-process adds every pair $uv$, $u\neq v$, joined by a path on exactly $k$ vertices in the current graph.
--
--   This is case (c) of the paper's lemma 'short paths', which feeds the 'far pairs' theorem; the Lean development states the latter in the form used by the upper bound in Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_fc.hex_47.Def_Cycbp_Far

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

theorem short_odd (hk7 : 7 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 2 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (ho : d % 2 = 1) : (PP k (d + 1) 3).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ := by sorry

end Cycbp
