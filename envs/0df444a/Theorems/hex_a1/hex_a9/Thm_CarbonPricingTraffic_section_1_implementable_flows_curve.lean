-- Prove2me | Theorems.hex_a1.hex_a9.Thm_CarbonPricingTraffic_section_1_implementable_flows_curve
-- name    : CarbonPricingTraffic.section_1_implementable_flows_curve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:39:06.926864+00:00
-- url     : https://prove2.me/theorems/a1a92e03-473b-5221-bf63-20804c7341e4
-- title:
--   Implementable flows form a compact connected curve (strictly monotone travel times)
-- statement:
--   Let the travel times $\tau$ be continuous and **strictly monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle>0\qquad\text{for all distinct }x,y\in F,$$
--   and consider a single externality class with constant nonnegative factors $g^0_{i,p}\ge0$. Then there are a continuous curve $t\mapsto x(t)$ and a price $T\ge0$ such that:
--
--   1. $\mathrm{WE}(t)=\{x(t)\}$ for every price $t$;
--   2. $x(t)=x(T)$ for all $t\ge T$;
--   3. the set of implementable flows equals the image of the price interval $[0,T]$,
--   $$\{x: x\in\mathrm{WE}(\lambda)\text{ for some }\lambda\ge0\}\;=\;x([0,T]);$$
--   4. in particular, the set of implementable flows is compact and connected.
--
--   The paper asks which flows are implementable (Question 1) and how to describe the equilibrium curve $\lambda\mapsto x(\lambda)$ (Question 4). For strictly monotone travel times the two answers coincide. The implementable flows are traced out by a single continuous curve, which stops moving once the price is high enough for the equilibrium to minimize the externality. So the implementable set is a compact, connected arc in the flow space.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, Questions 1 and 4 (p. 5), with Lemma 4.1 (p. 25) and Corollary 3.1 (p. 13), for strictly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The implementable flows form a compact connected curve for strictly monotone travel times**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1, Questions 1 and 4, p. 5: which flows are implementable, and the
equilibrium curve `λ ↦ x(λ)`; with Lemma 4.1, p. 25, and Corollary 3.1, p. 13). Let `τ` be
continuous and strictly monotone on `F` and let a single externality class have constant
nonnegative factors `g0`. Then there are a continuous curve `t ↦ x(t)` with `WE(t) = {x(t)}` and a
price `T ≥ 0` such that `x` is constant on `[T, ∞)` and the set of implementable flows is exactly
`x([0, T])`; in particular it is compact and connected. -/
theorem section_1_implementable_flows_curve (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    ∃ (xc : ℝ → N.Flow) (T : ℝ), Continuous xc ∧ 0 ≤ T ∧ (∀ t, N.WE1 τ g0 t = {xc t}) ∧
      (∀ t, T ≤ t → xc t = xc T) ∧
      {x | N.FlowImplementable τ (N.single g0) x} = xc '' Set.Icc 0 T ∧
      IsCompact {x | N.FlowImplementable τ (N.single g0) x} ∧
      IsConnected {x | N.FlowImplementable τ (N.single g0) x} := by sorry

end CarbonPricingTraffic
