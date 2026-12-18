-- Prove2me | Theorems.hex_ce.hex_bc.Thm_CarbonPricingTraffic_theorem_3_4_D_well_defined
-- name    : CarbonPricingTraffic.theorem_3_4_D_well_defined
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:29:09.166836+00:00
-- url     : https://prove2.me/theorems/cebc94ae-2a62-50f8-9db3-15d361fc5865
-- title:
--   Theorem 3.4 (proof): $D=\max_{x\in\mathcal F}\langle\tau(x),y-x\rangle$ is attained and nonnegative
-- statement:
--   Let $\mathcal F$ be the set of feasible flows of a network instance, let $\tau$ be continuous on $\mathcal F$, and let $y\in\mathcal F$. Then the maximum
--   $$
--   D:=\max_{x\in\mathcal F}\ \langle\tau(x),y-x\rangle\qquad\text{(eq. (4))}
--   $$
--   is attained at some $x_0\in\mathcal F$, and $D\ge0$.
--
--   This justifies the remark "As $\tau$ is continuous, the definition of $D$ is well-defined" at the start of the proof of Theorem 3.4. The sign $D\ge0$ (attained by choosing $x=y$) makes the price bound $\lambda_j\le D/(\alpha_j\delta_j)$ in (4) a nonnegative quantity.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 3.4, eq. (4), and its proof, p. 15

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **`D` is well defined, in Theorem 3.4** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, eq. (4) and proof of Theorem 3.4, p. 15: "As `τ`
is continuous, the definition of `D` is well-defined"). If `τ` is continuous on the feasible flows
`F` and `y ∈ F`, then `x ↦ ⟨τ(x), y - x⟩` attains its maximum `D` on `F` at some `x₀ ∈ F`, and
`D ≥ 0`. -/
theorem theorem_3_4_D_well_defined (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible) (y : N.Flow) (hy : y ∈ N.feasible) :
    ∃ x₀ ∈ N.feasible, (∀ x ∈ N.feasible,
      ∑ ip, τ x ip * (y ip - x ip) ≤ ∑ ip, τ x₀ ip * (y ip - x₀ ip)) ∧
      0 ≤ ∑ ip, τ x₀ ip * (y ip - x₀ ip) := by sorry

end CarbonPricingTraffic
