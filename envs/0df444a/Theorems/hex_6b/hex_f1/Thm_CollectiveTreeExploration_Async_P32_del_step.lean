-- Prove2me | Theorems.hex_6b.hex_f1.Thm_CollectiveTreeExploration_Async_P32_del_step
-- name    : CollectiveTreeExploration.Async.P32.del_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:51.392473+00:00
-- url     : https://prove2.me/theorems/6bf1b2fe-8e62-57e6-97b4-5f39917b85bd
-- title:
--   Potential inequality through a deletion
-- statement:
--   Throughout, $k\ge 2$, $T$ is a tree of the continuous tree-mining game with edge lengths $d_u$ and root $r$, $y=y(T)$ is the fractional minimizer of the multiscale power regularizer of $T$ (total mass $k$), masses $x_u,y_u$ of a vertex $u$ denote the total mass at or below $u$, and the potential of an integral configuration $x$ is
--
--   $$P(T,x,y)=8\sum_{u\neq r} d_u\Big(x_u-y_u-\tfrac12\Big)_+.$$
--
--   Let $x$ be an integral configuration satisfying invariant (I), let $l\neq r$ be a leaf such that another leaf survives, and let $T'$ be the tree after deleting $l$ (with suppression of $p_l$ if needed), $y'=y(T')$. Rule c) sends the miners of $l$ to the smallest surviving leaf below a sibling of $l$ and then performs the repairs of rule a) in $T'$ with respect to $y'$; let $x^1,\dots,x^N$ be the successive configurations and $x'=x^N$. Then
--
--   $$\sum_{i=1}^N\mathrm{OT}_d(x^{i-1},x^i)+P(T',x',y')\le 128\,\mathrm{OT}_d(y,y')+P(T,x,y),$$
--
--   with $x^0=x$ and all transports measured in the metric $d$ of $T$ before the deletion.
--
--   This is item d) of the potential argument of Proposition 3.2.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, proof of Proposition 3.2, Appendix A (pp.15–16), item d) Deletion

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.P32

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Potential inequality (Pot) through a deletion (proof of Proposition 3.2, Appendix A, p.16,
item d): when a non-root leaf `l` of a state satisfying invariant (I) is deleted (another leaf
survives), the cost of rule c) (evacuation to a sibling leaf and the subsequent repairs, charged
in the metric before the deletion) plus the potential after the deletion is at most `128` times
the transport of the fractional minimizer plus the potential before the deletion. -/
theorem del_step (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) (l : ℕ) (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) (hsurv : ∃ ℓ ∈ T.leaves, ℓ ≠ l) :
    T.transferCost x (T.deletionMoves k l x) +
        ENNReal.ofReal (8 * ∑ u ∈ (T.delete l).V.erase (T.delete l).root, (T.delete l).len u *
          max ((T.delete l).mass (WTree.toReal (responseEnd x (T.deletionMoves k l x))) u - (T.delete l).mass ((T.delete l).fracMin k) u - 1 / 2) 0) ≤
      128 * ENNReal.ofReal (T.OT (T.fracMin k) ((T.delete l).fracMin k)) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) := by sorry

end CollectiveTreeExploration.Async.P32
