-- Prove2me | Theorems.hex_be.hex_a8.Thm_CarbonPricingTraffic_section_7_affine_nonsymmetric_implementability_infinite
-- name    : CarbonPricingTraffic.section_7_affine_nonsymmetric_implementability_infinite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:45:43.041061+00:00
-- url     : https://prove2.me/theorems/bea82fc8-d1cf-5d4a-9d03-b9ee4418aa10
-- title:
--   Strictly monotone non-symmetric affine functions: infinite price of stability and implementability factor
-- statement:
--   Section 3.2 of the source (p. 16) defines the **implementability factor** $\sigma(\mathcal C)$ of a class $\mathcal C$ of externality functions: the least $\alpha\ge0$ such that scaling any strictly feasible budget by $\alpha$ makes it implementable. Proposition 3.1 bounds it from below by the **price of stability** $\mathrm{PoS}(\mathcal C)$. For symmetric positive semidefinite non-separable affine functions, [$\sigma(\mathcal C)\le4/3$](p2m:theorem/cc48d4e9-b147-5e82-aa29-2dbf4b42ed8a). This result shows that the bound collapses completely once symmetry is dropped, even under strict monotonicity.
--
--   **Setting.** In each instance, let $\mathcal C$ consist of the affine maps
--
--   $$
--   c(x)=Ax+b
--   $$
--
--   that are nonnegative on the feasible flows and whose matrix $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every $z\ne0$. The matrix $A$ need not be symmetric.
--
--   **Claim.**
--
--   1. $\mathcal C$ is a class of continuous functions $\mathcal F\to\mathbb R^{\mathcal P}_{\ge0}$.
--   2. $\mathrm{PoS}(\mathcal C)=\infty$.
--   3. $\sigma(\mathcal C)=\infty$.
--
--   So for externality functions from $\mathcal C$, no finite scaling of strictly feasible budgets makes all of them implementable. The tractable regime of Section 3.2 therefore genuinely depends on symmetry, or on a bound on the asymmetry such as the parameter $\gamma$ of Lemma 3.2. Strict monotonicity alone, which guarantees unique and continuous equilibria, does not suffice.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.2 (p. 16: implementability factor sigma(C), price of stability, Proposition 3.1 sigma(C) >= PoS(C)); Section 7 (p. 40), beyond separable functions

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Strictly monotone (non-symmetric) affine functions: infinite price of stability and
implementability factor** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Section 3.2, p. 16: the implementability factor `σ(C)`, the price of
stability `PoS(C)` and Proposition 3.1, `σ(C) ≥ PoS(C)`; Section 7, p. 40, going beyond
separable functions). Let `C` be the class of affine maps `c(x) = A x + b` with `A` strictly
monotone (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric) that are nonnegative on
the feasible flows (in each instance). Then `C` is a class of continuous functions
`F → ℝ^P_{≥0}`, and `PoS(C) = σ(C) = ∞`: no finite scaling of strictly feasible budgets makes them
all implementable when the externalities are drawn from `C`. -/
theorem section_7_affine_nonsymmetric_implementability_infinite :
    let C : FunctionClass := fun N c =>
      ∃ (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ),
        (∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) ∧
        (∀ x ∈ N.feasible, ∀ p, 0 ≤ c x p) ∧ c = fun x p => ∑ q, A p q * x q + b p
    IsContinuousClass C ∧ priceOfStability C = ⊤ ∧ implementabilityFactor C = ⊤ := by sorry

end CarbonPricingTraffic
