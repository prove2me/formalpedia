-- Prove2me | Theorems.hex_ac.hex_99.Thm_Cycbp_exists_odd_walkFn
-- name    : Cycbp.exists_odd_walkFn
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:49:13.766903+00:00
-- url     : https://prove2.me/theorems/ac99950d-efa5-5bcc-a96b-1a3a6cb74cf9
-- title:
--   Odd walks between any two vertices of a connected non-bipartite graph
-- statement:
--   Let $G$ be a simple graph on a vertex type $V$ which is connected and not $2$-colourable (that is, not bipartite). Then for any two vertices $x,y\in V$ (not necessarily distinct) there is an odd walk from $x$ to $y$: there exist $L\in\mathbb N$ and a *walk function* of length $L$ (`WalkFn G L u`): a map $u:\mathbb N\to V$, written $u_p=u(p)$, such that $u_pu_{p+1}$ is an edge of $G$ for every $p<L$ (only the values $u_0,\dots,u_L$ matter), such that
--
--   $$L \text{ is odd},\qquad u_0=x,\qquad u_L=y.$$
--
--   **Role.** This is the starting point of the even-case upper bound of Theorem 1.2 of Fabian, Morris and Szabó (*Slow graph bootstrap percolation I: Cycles*) for non-bipartite graphs: the existence of an odd walk between the two ends allows one to pick a *shortest* odd walk, which is then put into fold form and used to show that the two ends become adjacent in the $C_k$-process.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

universe u

theorem exists_odd_walkFn {V : Type u} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : ¬ G.Colorable 2) (x y : V) :
    ∃ (L : ℕ) (u : ℕ → V), Odd L ∧ WalkFn G L u ∧ u 0 = x ∧ u L = y := by sorry

end Cycbp
