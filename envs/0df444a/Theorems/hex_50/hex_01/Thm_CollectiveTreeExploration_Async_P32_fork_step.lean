-- Prove2me | Theorems.hex_50.hex_01.Thm_CollectiveTreeExploration_Async_P32_fork_step
-- name    : CollectiveTreeExploration.Async.P32.fork_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:50.970119+00:00
-- url     : https://prove2.me/theorems/50012fcd-9eab-5e6f-b39a-8227b4c8d642
-- title:
--   Potential inequality through a fork
-- statement:
--   Throughout, $k\ge 2$, $T$ is a tree of the continuous tree-mining game with edge lengths $d_u$ and root $r$, $y=y(T)$ is the fractional minimizer of the multiscale power regularizer of $T$ (total mass $k$), masses $x_u,y_u$ of a vertex $u$ denote the total mass at or below $u$, and the potential of an integral configuration $x$ is
--
--   $$P(T,x,y)=8\sum_{u\neq r} d_u\Big(x_u-y_u-\tfrac12\Big)_+.$$
--
--   Let $x$ be an integral configuration satisfying invariant (I), and let a leaf $l$ with $x_l\ge 3$ receive $m$ children, $2\le m\le x_l-1$. Rule b) splits the $x_l$ miners as evenly as possible among the children and gives them the common edge length $\delta\in(0,1]$ chosen by the strategy; let $T'$ be the forked tree, $x'$ the split configuration and $y'=y(T')$. Then
--
--   $$\mathrm{OT}_{d'}(x,x')+P(T',x',y')\le 128\,\mathrm{OT}_{d'}(y,y')+P(T,x,y),$$
--
--   where $\mathrm{OT}_{d'}$ is computed in $T'$ (the mass of $x$ and $y$ at $l$ sits on the now internal vertex $l$).
--
--   This is item c) of the potential argument of Proposition 3.2.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, proof of Proposition 3.2, Appendix A (pp.15–16), item c) Fork

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.P32

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Potential inequality (Pot) through a fork (proof of Proposition 3.2, Appendix A, p.16,
item c): when a leaf `l` holding `x_l ≥ 3` miners of a state satisfying invariant (I) is forked
into `2 ≤ m ≤ x_l - 1` children of the length `δ` chosen by rule b), the cost of the even split
plus the potential after the fork is at most `128` times the transport of the fractional
minimizer (in the forked tree) plus the potential before the fork. -/
theorem fork_step (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) (l m : ℕ) (hl : l ∈ T.leaves)
    (h3 : 3 ≤ x l) (hm : 2 ≤ m) (hmx : m ≤ x l - 1) :
    (T.fork l m (T.forkLength k l m x)).transferCost x [T.forkSplit l m x] +
        ENNReal.ofReal (8 * ∑ u ∈ (T.fork l m (T.forkLength k l m x)).V.erase (T.fork l m (T.forkLength k l m x)).root, (T.fork l m (T.forkLength k l m x)).len u *
          max ((T.fork l m (T.forkLength k l m x)).mass (WTree.toReal (T.forkSplit l m x)) u - (T.fork l m (T.forkLength k l m x)).mass ((T.fork l m (T.forkLength k l m x)).fracMin k) u - 1 / 2) 0) ≤
      128 * ENNReal.ofReal ((T.fork l m (T.forkLength k l m x)).OT (T.fracMin k)
          ((T.fork l m (T.forkLength k l m x)).fracMin k)) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) := by sorry

end CollectiveTreeExploration.Async.P32
