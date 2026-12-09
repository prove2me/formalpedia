-- Prove2me | Theorems.hex_95.hex_ed.Thm_Cycbp_mv_chord_down_prime
-- name    : Cycbp.mv_chord_down_prime
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:05:04.408656+00:00
-- url     : https://prove2.me/theorems/95ed53cb-9234-5135-9445-4b15ecce6132
-- title:
--   Chord move: a vertex adjacent to $c_p$ and $c_{p-g}$ creates the chord $c_{p-1}c_{p-g-2}$ after one round
-- statement:
--   Let $k\ge 1$ and let $c_0,\dots,c_{k-1}$ be distinct vertices of a vertex set $V$; indices are read modulo $k$, i.e. $c_j:=c_{j \bmod k}$ for every integer $j$. Let $G$ be a graph on $V$ containing the $k$-cycle $C=c_0c_1\cdots c_{k-1}c_0$, that is, $c_jc_{j+1}$ is an edge of $G$ for every $j\in\mathbb Z$. A vertex is *off the cycle* if it is none of the $c_i$. Let $k\ge3$, let $w$ be a vertex off the cycle, let $p\in\mathbb Z$ and let $g$ be a natural number with $1\le g\le k-2$. If $wc_p$ and $wc_{p-g}$ are edges of $G$, then
--
--   $$c_{p-1}\,c_{p-g-2}\in E(G_1).$$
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

theorem mv_chord_down_prime (hk3 : 3 ≤ k) {w : V} (hw : Off c w) {p : ℤ} {g : ℕ} (hg1 : 1 ≤ g)
    (hg : g + 2 ≤ k) (h1 : G.Adj w (cyc hk c p)) (h2 : G.Adj w (cyc hk c (p - g))) :
    (step k G).Adj (cyc hk c (p - 1)) (cyc hk c (p - g - 2)) := by sorry

end Cyc

end Cycbp
