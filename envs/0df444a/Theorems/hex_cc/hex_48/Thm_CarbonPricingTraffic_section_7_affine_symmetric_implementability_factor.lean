-- Prove2me | Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_section_7_affine_symmetric_implementability_factor
-- name    : CarbonPricingTraffic.section_7_affine_symmetric_implementability_factor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:42:26.877464+00:00
-- url     : https://prove2.me/theorems/cc48d4e9-b147-5e82-aa29-2dbf4b42ed8a
-- title:
--   Symmetric non-separable affine externalities: implementability factor $\sigma(C) \le 4/3$
-- statement:
--   Section 3.2 of the source (pp. 14–16) measures how far a feasible emission budget must be relaxed before it can be implemented by prices. It introduces the **implementability factor** $\sigma(\mathcal C)$ of a class $\mathcal C$ of externality functions and shows
--
--   $$
--   \sigma(\mathcal C)\le R(\mathcal C)\le\frac1{1-\beta(\mathcal C)} ,
--   $$
--
--   which gives the factor $4/3$ for separable affine functions. This result obtains the same factor $4/3$ for **non-separable** affine externalities whose interaction matrix is symmetric positive semidefinite, one of the extensions beyond separable functions mentioned in Section 7.
--
--   **Setting.** In each instance, let $\mathcal C$ consist of the affine maps
--
--   $$
--   c(x)=Ax+b ,
--   $$
--
--   where $A$ is symmetric positive semidefinite, $b\ge0$, and $c$ is nonnegative on the feasible flows.
--
--   **Claim.**
--
--   1. $\mathcal C$ is a class of continuous functions $\mathcal F\to\mathbb R^{\mathcal P}_{\ge0}$.
--   2. $\sigma(\mathcal C)\le R(\mathcal C)\le\frac43$.
--
--   So in every instance with continuous travel times whose externality functions belong to $\mathcal C$, every strictly feasible budget vector becomes implementable by prices once it is scaled by any factor above $4/3$. The guarantee known for separable affine emission models therefore extends unchanged to symmetric non-separable ones. Examples include emissions that depend on the loads of overlapping paths through a symmetric interaction matrix.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (pp. 14-16: R(C), implementability factor sigma(C), sigma(C) <= R(C) <= 1/(1-beta(C)), value 4/3 for affine functions); Section 7 (p. 40), beyond separable functions

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Symmetric non-separable affine externalities: implementability factor at most `4/3`**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 3.2, pp. 14–16: `R(C)`, the implementability factor `σ(C)`, the
bound `σ(C) ≤ R(C) ≤ 1/(1 − β(C))`, and the value `4/3` for separable affine functions; Section 7,
p. 40, going beyond separable functions). Let `C` be the class of affine maps
`c(x) = A x + b` with `A` symmetric positive semidefinite and `b ≥ 0` that are nonnegative on the
feasible flows (in each instance). Then `C` is a class of continuous functions
`F → ℝ^P_{≥0}`, and `σ(C) ≤ R(C) ≤ 4/3`: in every instance with continuous travel times whose
externality functions belong to `C`, every strictly feasible budget becomes implementable after
scaling by any factor above `4/3`. -/
theorem section_7_affine_symmetric_implementability_factor :
    let C : FunctionClass := fun N c =>
      ∃ (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ), (∀ p q, A p q = A q p) ∧
        (∀ z : N.Flow, 0 ≤ ∑ p, z p * ∑ q, A p q * z q) ∧ (∀ p, 0 ≤ b p) ∧
        (∀ x ∈ N.feasible, ∀ p, 0 ≤ c x p) ∧ c = fun x p => ∑ q, A p q * x q + b p
    IsContinuousClass C ∧ implementabilityFactor C ≤ smoothnessBound C ∧
      smoothnessBound C ≤ ENNReal.ofReal (4 / 3) := by sorry

end CarbonPricingTraffic
