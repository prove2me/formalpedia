-- Prove2me | Theorems.hex_a9.hex_00.Thm_CarbonPricingTraffic_section_1_equilibrium_curve_strictly_monotone
-- name    : CarbonPricingTraffic.section_1_equilibrium_curve_strictly_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:16:39.258333+00:00
-- url     : https://prove2.me/theorems/a90081bd-402f-5849-b8c7-c43b8931fe57
-- title:
--   The equilibrium curve for strictly monotone travel times
-- statement:
--   Let the travel times $\tau$ be continuous and **strictly monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle>0\qquad\text{for all distinct }x,y\in F,$$
--   and consider a single externality class with constant nonnegative factors $g^0_{i,p}\ge0$, so $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. Then there is an **equilibrium curve** $t\mapsto x(t)$ with the following properties:
--
--   1. $x$ is continuous, and $\mathrm{WE}(t)=\{x(t)\}$ for every price $t\in\mathbb R$.
--   2. The externality $t\mapsto G(x(t))$ is nonincreasing.
--   3. There is a price $T\ge0$ such that for every $t\ge T$, $x(t)$ minimizes $G$ over $F$.
--   4. Every budget $B$ with
--   $$\min_{y\in F}G(y)\;\le\;B\;\le\;G(x(0))$$
--   is met exactly: $G(x(t))=B$ for some $t\in[0,T]$.
--
--   The paper's Question 4 (Section 1) asks whether one can describe the entire equilibrium curve $\lambda\mapsto x(\lambda)$ for a single externality class. For strictly monotone travel times the curve is unique and continuous. Its externality profile decreases from the unpriced value $G(x(0))$ to the minimum $\min_F G$, which it reaches at a finite price (Corollary 3.1). By continuity, every budget between these two values is attained with equality.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, Question 4 (p. 5), Lemma 4.1 (p. 25) and Corollary 3.1 (p. 13), for strictly monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_d6.hex_22.Def_CarbonPricingTraffic_Threshold

namespace CarbonPricingTraffic

/-- **The equilibrium curve for strictly monotone travel times** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, Question 4, p. 5:
"can we describe ... an entire equilibrium curve `λ ↦ x(λ)` such that `x(λ) ∈ WE(λ)`?", together
with Lemma 4.1, p. 25, and Corollary 3.1, p. 13). Let `τ` be continuous and strictly monotone on
`F` and let a single externality class have constant nonnegative factors `g0`. Then there is a
continuous curve `t ↦ x(t)` with `WE(t) = {x(t)}` for all `t`, along which `G(x(t))` is
nonincreasing; there is a price `T ≥ 0` from which on `x(t)` minimizes `G` over `F`; and every
budget `B` between `min_F G` and the unpriced externality `G(x(0))` is met exactly,
`G(x(t)) = B`, at some price `t ∈ [0, T]`. -/
theorem section_1_equilibrium_curve_strictly_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    ∃ xc : ℝ → N.Flow, Continuous xc ∧ (∀ t, N.WE1 τ g0 t = {xc t}) ∧
      Antitone (fun t => N.G1 g0 (xc t)) ∧
      ∃ T : ℝ, 0 ≤ T ∧ (∀ t, T ≤ t → ∀ y ∈ N.feasible, N.G1 g0 (xc t) ≤ N.G1 g0 y) ∧
        ∀ B : ℝ, (∃ y ∈ N.feasible, N.G1 g0 y ≤ B) → B ≤ N.G1 g0 (xc 0) →
          ∃ t ∈ Set.Icc 0 T, N.G1 g0 (xc t) = B := by sorry

end CarbonPricingTraffic
