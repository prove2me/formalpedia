-- Prove2me | Theorems.hex_5f.hex_ba.Thm_CarbonPricingTraffic_corollary_4_2_factor_exact
-- name    : CarbonPricingTraffic.corollary_4_2_factor_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:17:45.840615+00:00
-- url     : https://prove2.me/theorems/5fbab755-ee02-51b5-9a86-594ee6cc29b2
-- title:
--   Homogeneous convex potentials: $\mathrm{PoS}=\sigma=R=1$
-- statement:
--   Let $\mathcal C_{\mathrm{hom}}$ be the class (over all instances) of functions $c:F\to\mathbb R^P_{\ge0}$ that are continuous on $F$ and admit a convex potential $\Psi$ that is positively homogeneous of some degree $\kappa\ge0$. Then
--   $$
--   \mathrm{PoS}(\mathcal C_{\mathrm{hom}})=\sigma(\mathcal C_{\mathrm{hom}})=R(\mathcal C_{\mathrm{hom}})=1 .
--   $$
--   Here PoS is the price of stability, $\sigma$ the implementability factor, and $R$ the smoothness bound of Section 3.2.
--
--   So Corollary 4.2(1), which says that every strictly feasible budget is implementable for externalities with homogeneous convex potentials, is optimal in the sense of Section 3.2. Budgets need no relaxation, and the factor $1$ is the least possible for any class containing a function with positive equilibrium cost.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.2 statement 1 (p. 22) and Section 3.2 (pp. 14-17: Corollary 3.2, Proposition 3.1)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Homogeneous convex potentials: `PoS = σ = R = 1`** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Corollary 4.2, statement 1, p. 22, in the
language of Section 3.2, pp. 14–17: Corollary 3.2, Proposition 3.1 and the chain
`PoS(C) ≤ σ(C) ≤ R(C)`). For the class `C_hom` of functions that are continuous and nonnegative on
`F` and have a convex potential which is positively homogeneous of some degree `κ ≥ 0` (as in
`corollary_4_2_factor`), the price of stability, the implementability factor and the smoothness bound
all equal `1`. -/
theorem corollary_4_2_factor_exact :
    let C : FunctionClass := fun N c => ContinuousOn c N.feasible ∧
        (∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip) ∧
        ∃ (Ψ : N.Flow → ℝ) (κ : ℝ), 0 ≤ κ ∧ IsConvexPotential N.feasible Ψ c ∧
          PosHomogeneous Ψ κ
    priceOfStability C = 1 ∧ implementabilityFactor C = 1 ∧ smoothnessBound C = 1 := by sorry

end CarbonPricingTraffic
