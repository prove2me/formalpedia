-- Prove2me | Theorems.hex_c5.hex_a9.Thm_SpectralAmpFQ_eq_50_lambda_sos_scaling
-- name    : SpectralAmpFQ.eq_50_lambda_sos_scaling
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:07.135137+00:00
-- url     : https://prove2.me/theorems/c5a96e21-95ba-54e2-8ac2-7424c4fb0f91
-- title:
--   Eq. (50): $\lambda_{\mathrm{SOS}}=O(\eta\Delta^{-2}+\eta^2\Delta^{-1})$ under charge neutrality
-- statement:
--   For every $c_Z\ge0$ there is $C>0$ such that, for all $\eta\ge1$, $n_p\ge1$ ($N^{1/3}=2^{n_p}-1$), $\Omega>0$ and $Z_{\mathrm{tot}}$ with $0\le Z_{\mathrm{tot}}\le c_Z\eta$ (charge neutrality, $Z_{\mathrm{tot}}=O(\eta)$),
--   $$\lambda_{\mathrm{SOS}}=\lambda_T+\big((\eta+Z_{\mathrm{tot}})^2+\eta\big)\lambda_{\mathrm{out}}\le C\,(\eta\Delta^{-2}+\eta^2\Delta^{-1}),\qquad\Delta^{-1}=N^{1/3}/\Omega^{1/3}.$$
--
--   Differences from the source:
--   - reading: "Assuming charge neutrality, Z_tot = O(η)" → hypotheses 0 ≤ Z_tot ≤ c_Z·η with C depending only on c_Z; reason: the paper states charge neutrality as an assumption of Section III; Z_tot is a sum of positive charges
--   - reading: O(η∆^{-2} + η²∆^{-1}) → ∃ C > 0 (depending only on c_Z) uniform in η ≥ 1, n_p ≥ 1, Ω > 0; reason: uniform reading of O(·); η ≥ 1 is the physical range (with η = 0 the claim is the λ_out-free bound and also holds)
--   - encoding: Z_tot = Σ_ℓ ζ_ℓ → a real parameter Z_tot; reason: λ_SOS depends on the nuclei only through Z_tot; every charge configuration gives such a Z_tot
-- source:
--   arXiv:2607.15358v1, Eq. (50) (scaling of λSOS), p. 8

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (50) (arXiv:2607.15358v1, p. 8). Assuming charge neutrality in the form
`0 ≤ Z_tot ≤ c_Z η`, `λ_SOS = λ_T + ((η + Z_tot)² + η) λ_out = O(η Δ⁻² + η² Δ⁻¹)`, the constant
depending only on `c_Z` (`N^{1/3} = 2^{n_p} - 1`, `Δ⁻¹ = N^{1/3}/Ω^{1/3}`). -/
theorem eq_50_lambda_sos_scaling (cZ : ℝ) (hcZ : 0 ≤ cZ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η np : ℕ) (Ω Ztot : ℝ), 1 ≤ η → 1 ≤ np → 0 < Ω →
      0 ≤ Ztot → Ztot ≤ cZ * η →
      lamSOS η np Ω Ztot ≤
        C * (η * invSpacing (npGrid np) Ω ^ 2 + (η : ℝ) ^ 2 * invSpacing (npGrid np) Ω) := by sorry

end SpectralAmpFQ
