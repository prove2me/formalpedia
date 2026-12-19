-- Prove2me | Theorems.hex_5d.hex_84.Thm_DynThreshRD_static_rd_marginal_policy_effect_v2
-- name    : DynThreshRD.static_rd_marginal_policy_effect_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:49:39.039703+00:00
-- url     : https://prove2.me/theorems/5d844946-8d6f-5293-bc8d-626df2c15f78
-- title:
--   Lemma 1 — the static RD estimand as a marginal policy effect
-- statement:
--   Let one joint law of (Y(0), Y(1), Z) be used for every cutoff, let Z have a (Borel measurable) density f that is continuous and positive at c, and let (Borel measurable) versions μ_0, μ_1 of the conditional response functions μ_a(z) = E[Y(a) | Z = z] be continuous at c. Then c' ↦ V(π_{c'}) = E[Y(1{Z ≥ c'})] and c' ↦ E_{π_{c'}}[A] = P(Z ≥ c') are differentiable at c, with derivatives -(μ_1(c) - μ_0(c)) f(c) and -f(c); hence τ_RD = (∂/∂c) V(π_c) / (∂/∂c) E_{π_c}[A] and (∂/∂c) E_{π_c}[A] = -f(c), where τ_RD is the discontinuity (1).
--
--   Differences from the source:
--   - encoding: the distribution of {Y(0), Y(1), Z} is exogenous to the cutoff → one probability law on ℝ³ used for every cutoff c'; reason: this is the meaning of exogeneity in the source
--   - encoding: mu_a(z) := E[Y(a) | Z = z], and tau_RD of (1) as lim_{z↓c} E[Y|Z=z] - lim_{z↑c} E[Y|Z=z] → μ_a a version: Y(a) integrable and E[Y(a); Z ∈ B] = ∫_B μ_a f for Borel B; tau_RD = limUnder (𝓝[>] c) μ_1 - limUnder (𝓝[<] c) μ_0, since E[Y | Z = z] = μ_{1{z ≥ c}}(z) in the sharp design; reason: conditional expectations are versions; the continuous versions are the ones the source uses
--   - encoding: (2) as an identity between derivatives → the two derivatives are asserted to exist (HasDerivAt) together with the identities (2); reason: (2) presupposes the derivatives
--   - encoding: a density f and conditional expectations μ_a(z) = E[Y(a) | Z = z] → f, μ_0 and μ_1 are assumed Borel measurable; reason: densities and versions of conditional expectations are measurable by definition, but the defining identity E[Y(a); Z ∈ B] = ∫_B μ_a f is a Bochner integral, which is 0 for a non-measurable integrand and then constrains nothing
--
--   **Formalization Note.** This statement supersedes `DynThreshRD.static_rd_marginal_policy_effect`, which did not require measurability and was disproved with a non-measurable $\mu_0$ (equal to $1+z$ on a saturated non-measurable set and to $1$ elsewhere), for which every integral $\int_B \mu_0 f$ takes the default value $0$. The only change is the three measurability hypotheses on $f$, $\mu_0$, $\mu_1$.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Lemma 1, p. 3

import Definitions.hex_a2.hex_41.Def_DynThreshRD_StaticRD

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD

/-- Lemma 1, Ghosh and Wager, arXiv:2512.15244v2, p. 3: if the law of `(Y(0), Y(1), Z)` does
not depend on the cutoff, `Z` has a density `f` continuous and positive at `c`, and the
conditional response functions `μ_a(z) = E[Y(a) | Z = z]` are continuous at `c`, then
`τ_RD = (∂/∂c) V(π_c) / (∂/∂c) E_{π_c}[A]` and `(∂/∂c) E_{π_c}[A] = -f(c)` (2); both cutoff
derivatives exist.

The density `f` and the versions `μ_0`, `μ_1` are Borel measurable functions. These three
hypotheses are what distinguishes this statement from the superseded
`DynThreshRD.static_rd_marginal_policy_effect`: without them the Bochner integrals in
`IsCondResponse` take the value `0` on non-measurable integrands and constrain nothing. -/
theorem static_rd_marginal_policy_effect_v2 (ν : Measure (ℝ × ℝ × ℝ)) [IsProbabilityMeasure ν]
    (f μ0 μ1 : ℝ → ℝ) (c : ℝ)
    (hfm : Measurable f) (hμ0m : Measurable μ0) (hμ1m : Measurable μ1)
    (hf : IsZDensity ν f) (hfc : ContinuousAt f c) (hfpos : 0 < f c)
    (hμ0 : IsCondResponse ν f false μ0) (hμ1 : IsCondResponse ν f true μ1)
    (hμ0c : ContinuousAt μ0 c) (hμ1c : ContinuousAt μ1 c) :
    HasDerivAt (staticValue ν) (-(μ1 c - μ0 c) * f c) c ∧
    HasDerivAt (staticTreatRate ν) (-f c) c ∧
    staticTauRD c μ0 μ1 = deriv (staticValue ν) c / deriv (staticTreatRate ν) c ∧
    deriv (staticTreatRate ν) c = -f c := by sorry

end DynThreshRD
