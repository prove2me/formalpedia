-- Prove2me | Theorems.hex_81.hex_30.Thm_SpectralAmpFQ_eq_3_lambda_eff_phase_sensitivity
-- name    : SpectralAmpFQ.eq_3_lambda_eff_phase_sensitivity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:07.052348+00:00
-- url     : https://prove2.me/theorems/81300a4f-e230-5493-9444-316f0d5f4bcd
-- title:
--   Eq. (3): $\lambda_{\mathrm{eff}}=|d\phi_0/dE_0|^{-1}=\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}$
-- statement:
--   Let $\phi(E)=\arccos\big(2(E+\beta)/\lambda_{\mathrm{SOS}}-1\big)$ be the walk eigenphase of Eq. (2), and suppose $E_{\mathrm{gap}}=E_0+\beta$ satisfies $0<E_{\mathrm{gap}}<\lambda_{\mathrm{SOS}}$. Then $\phi$ is differentiable at $E_0$ with
--   $$\frac{d\phi}{dE}(E_0)=-\frac{1}{\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}},\qquad\text{so}\qquad\lambda_{\mathrm{eff}}=\Big|\frac{d\phi_0}{dE_0}\Big|^{-1}=\sqrt{(\lambda_{\mathrm{SOS}}-E_{\mathrm{gap}})E_{\mathrm{gap}}}.$$
--
--   Differences from the source:
--   - reading: λ_eff ≡ |dϕ₀/dE₀|^{-1} = √((λ_SOS − E_gap)E_gap), E_gap ≥ 0 "arbitrarily small" → stated for 0 < E₀ + β < λ_SOS: HasDerivAt with the explicit derivative, and |deriv ϕ E₀|⁻¹ = √((λ_SOS − E_gap)E_gap); reason: arccos is not differentiable at ±1, i.e. at E_gap ∈ {0, λ_SOS}, where the left side is undefined; the open range is where (3) has a meaning
--   - generalization: λ_SOS, β the SOS normalization and shift of H → arbitrary reals λ, β with 0 < E₀ + β < λ; reason: the identity is a calculus fact about the formula (2); it specializes to the SOS values
-- source:
--   arXiv:2607.15358v1, Eq. (3) (λeff as the inverse phase sensitivity), p. 3

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (3) (arXiv:2607.15358v1, p. 3). With the walk eigenphase
`ϕ(E) = arccos(2(E + β)/λ_SOS - 1)` of Eq. (2) and `E_gap = E₀ + β` in the open range
`0 < E_gap < λ_SOS`, `ϕ` is differentiable at `E₀` with `dϕ/dE₀ = -1/√((λ_SOS - E_gap) E_gap)`, so
`λ_eff = |dϕ₀/dE₀|⁻¹ = √((λ_SOS - E_gap) E_gap)`. -/
theorem eq_3_lambda_eff_phase_sensitivity (lam β E₀ : ℝ) (hgap : 0 < E₀ + β)
    (hlt : E₀ + β < lam) :
    HasDerivAt (fun E : ℝ => Real.arccos (2 * (E + β) / lam - 1))
      (-1 / Real.sqrt ((lam - (E₀ + β)) * (E₀ + β))) E₀ ∧
    |deriv (fun E : ℝ => Real.arccos (2 * (E + β) / lam - 1)) E₀|⁻¹ = lamEff lam (E₀ + β) := by sorry

end SpectralAmpFQ
