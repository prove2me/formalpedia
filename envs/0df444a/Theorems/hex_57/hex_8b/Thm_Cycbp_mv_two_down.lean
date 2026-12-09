-- Prove2me | Theorems.hex_57.hex_8b.Thm_Cycbp_mv_two_down
-- name    : Cycbp.mv_two_down
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:03:26.106662+00:00
-- url     : https://prove2.me/theorems/578b9bf7-0d81-52ff-957e-de129fe85463
-- title:
--   Two-step move: a pendant edge $uc_j$ on a $k$-cycle yields $uc_{j-2}$ after one round
-- statement:
--   Let $k\ge 1$ and let $c_0,\dots,c_{k-1}$ be distinct vertices of a vertex set $V$; indices are read modulo $k$, i.e. $c_j:=c_{j \bmod k}$ for every integer $j$. Let $G$ be a graph on $V$ containing the $k$-cycle $C=c_0c_1\cdots c_{k-1}c_0$, that is, $c_jc_{j+1}$ is an edge of $G$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is none of the $c_i$. Let $k\ge3$, let $u$ be a vertex off the cycle and let $j\in\mathbb Z$ be such that $uc_j$ is an edge of $G$. Then
--
--   $$uc_{j-2}\in E(G_1).$$
--
--   Here $G_1$ denotes the graph after one round of the $C_k$-bootstrap process: $xy$ is an edge of $G_1$ if it is an edge of $G$, or if $x\neq y$ and $G$ contains a path on exactly $k$ vertices from $x$ to $y$ (so that adding $xy$ closes a copy of $C_k$).
--
--   This is one of the four elementary 'moves' (two-step, bridge, landing, chord) that the paper uses, in its section on close pairs, to prove the theorem 'a cycle with a vertex attached'; that theorem in turn yields the 'close pairs' theorem in the Lean proof of Theorem 1.2 for odd $k$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

section Cyc

variable (hk : 0 < k) {c : Fin k → V} (hc : Function.Injective c)

variable {G : SimpleGraph V} (hcyc : CycOf hk c G)
include hc hcyc

theorem mv_two_down (hk3 : 3 ≤ k) {u : V} (hu : Off c u) {j : ℤ} (h : G.Adj u (cyc hk c j)) :
    (step k G).Adj u (cyc hk c (j - 2)) := by sorry

end Cyc

end Cycbp
