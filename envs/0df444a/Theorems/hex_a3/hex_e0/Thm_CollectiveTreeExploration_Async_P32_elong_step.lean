-- Prove2me | Theorems.hex_a3.hex_e0.Thm_CollectiveTreeExploration_Async_P32_elong_step
-- name    : CollectiveTreeExploration.Async.P32.elong_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:38:50.912124+00:00
-- url     : https://prove2.me/theorems/a3e02f73-2fd8-5e70-8cec-1b79286017bd
-- title:
--   Potential inequality through an elongation
-- statement:
--   Throughout, $k\ge 2$, $T$ is a tree of the continuous tree-mining game with edge lengths $d_u$ and root $r$, $y=y(T)$ is the fractional minimizer of the multiscale power regularizer of $T$ (total mass $k$), masses $x_u,y_u$ of a vertex $u$ denote the total mass at or below $u$, and the potential of an integral configuration $x$ is
--
--   $$P(T,x,y)=8\sum_{u\neq r} d_u\Big(x_u-y_u-\tfrac12\Big)_+.$$
--
--   Let $x$ be an integral configuration satisfying invariant (I) ($y_\ell\ge1/2$, $1\le x_\ell<y_\ell+3/2$ at every leaf), let $l\neq r$ be a leaf, and consider the elongation of the edge $(p_l,l)$ for a duration $\tau\ge0$, during which the player follows rule a) along the minimizers $y(s)$ of the elongated trees $T_s$, producing the planned trajectory $x(s)$. Assume $x_l(s)\ge 2$ for $0\le s<\tau$ (the elongation is legal). Then $s\mapsto x(s)$ is measurable and
--
--   $$\mathrm{OT}_d(x,x(0))+\int_0^\tau x_l(s)\,ds+\mathrm{Var}_{[0,\tau]}(x)+P(T_\tau,x(\tau),y(\tau))\le 128\Big(\int_0^\tau y_l(s)\,ds+\mathrm{Var}_{[0,\tau]}(y)\Big)+P(T,x,y),$$
--
--   where $\mathrm{Var}$ is the total variation of a trajectory measured with the metric of the current tree at the left endpoint of each partition interval (jumps included).
--
--   This is item b) of the potential argument of Proposition 3.2.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, proof of Proposition 3.2, Appendix A (pp.15–16), item b) Elongation

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.P32

open scoped BigOperators ENNReal
open CollectiveTreeExploration.Async

/-- Potential inequality (Pot) through an elongation (proof of Proposition 3.2, Appendix A,
p.15–16, item b): along the elongation of a non-root leaf `l` for a legal duration `τ` (the
planned configuration keeps at least two miners on `l` before time `τ`), starting from a state
satisfying invariant (I), the planned trajectory of rule a) is measurable, and its cost (initial
transfer, service and movement) plus the final potential is at most `128` times the cost of the
fractional minimizer plus the initial potential. -/
theorem elong_step (k : ℕ) (hk : 2 ≤ k) (T : WTree) (hT : T.IsGameTree) (x : ℕ → ℕ)
    (hx : T.IsIntConfig k x) (hI : T.InvI x (T.fracMin k)) (l : ℕ) (hl : l ∈ T.leaves)
    (hlr : l ≠ T.root) (τ : ℝ) (hτ : 0 ≤ τ)
    (hplan : ∀ s ∈ Set.Ico 0 τ, 2 ≤ T.elongTrajectory k l x s l) :
    (∀ v : ℕ, Measurable (fun s : ℝ => T.elongTrajectory k l x s v)) ∧
    ENNReal.ofReal (T.OT (WTree.toReal x) (WTree.toReal (T.elongTrajectory k l x 0))) +
        T.elongCost l τ (fun s => WTree.toReal (T.elongTrajectory k l x s)) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, (T.elongAt l τ).len u *
          max (T.mass (WTree.toReal (T.elongTrajectory k l x τ)) u - T.mass ((T.elongAt l τ).fracMin k) u - 1 / 2) 0) ≤
      128 * T.elongCost l τ (fun s => (T.elongAt l s).fracMin k) +
        ENNReal.ofReal (8 * ∑ u ∈ T.V.erase T.root, T.len u *
          max (T.mass (WTree.toReal (x)) u - T.mass (T.fracMin k) u - 1 / 2) 0) := by sorry

end CollectiveTreeExploration.Async.P32
