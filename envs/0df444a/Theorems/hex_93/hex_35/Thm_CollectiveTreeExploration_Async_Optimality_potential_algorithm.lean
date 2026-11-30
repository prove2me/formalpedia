-- Prove2me | Theorems.hex_93.hex_35.Thm_CollectiveTreeExploration_Async_Optimality_potential_algorithm
-- name    : CollectiveTreeExploration.Async.Optimality.potential_algorithm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:48.191973+00:00
-- url     : https://prove2.me/theorems/9335770c-7f85-5f6d-b3f8-9509c7dd1996
-- title:
--   Potential-based algorithm: $\mathrm{Cost}(z)\le 8\,\mathrm{Cost}(x)+3D$ and $z_\ell>0\Rightarrow x_\ell>2^{-w}$
-- statement:
--   Let $w\ge 1$ and let $x(\cdot)$ be a deterministic fractional tree traversal algorithm on well-formed instances of width at most $w$. Then there is a deterministic fractional algorithm $z(\cdot)$ on the same instances such that, on every well-formed instance of width at most $w$ and depth $D$,
--   $$\mathrm{Cost}(z)\le 8\,\mathrm{Cost}(x)+3D,$$
--   and at the end of every such instance, for every active leaf $\ell$,
--   $$z_\ell>0\ \Longrightarrow\ x_\ell>2^{-w}.$$
--
--   The algorithm $z$ is the potential-based algorithm of Cosson–Massoulié: with $\delta(t)$ the "random depth-first search" configuration ($\delta_u=\prod_{v}1/c^+_{p(v)}$ over the ancestors $v$ of $u$, where $c^+$ counts children with active descendants), and the potential $\mathcal D(\delta,x,z)=\sum_u(z_u+\delta_u-2x_u)_+$, $z(t)$ minimizes $\mathrm{OT}^\uparrow(z(t-1),z)+\mathcal D(\delta(t),x(t),z)$ over configurations on $L(t)$ (ties broken by maximizing $\mathrm{OT}^\uparrow$). The two displayed properties are equations (4) and (5) of the source, combined with $\delta_\ell\ge 2^{1-w}$ (Lemma B.1).
-- source:
--   Cosson–Massoulié, 'Asynchronous Collective Tree Exploration: Communication Meets Randomness' (2025), §5.2, equations (4)–(14) (pp. 10–13) and Lemma B.1 (p. 18).

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- CM25 §5.2, eqs. (4)–(5): from any width-`w` fractional algorithm `x`, the potential-based
algorithm `z` satisfies `Cost(z) ≤ 8 Cost(x) + 3D` and puts mass only on leaves where
`x` has mass more than `2^{-w}`. -/
theorem potential_algorithm (w : ℕ) (hw : 1 ≤ w) (x : LB.FracAlg) (hx : LB.FeasibleW w x) :
    ∃ z : LB.FracAlg, LB.FeasibleW w z ∧
      ∀ h : List LB.Update, LB.WellFormed h → LB.HasWidth w h →
        LB.cost z h ≤ 8 * LB.cost x h + 3 * (LB.depth h : ℝ) ∧
        ∀ ℓ ∈ LB.layer h, 0 < z h ℓ → 1 / (2 : ℝ) ^ w < x h ℓ := by sorry

end CollectiveTreeExploration.Async.Optimality
