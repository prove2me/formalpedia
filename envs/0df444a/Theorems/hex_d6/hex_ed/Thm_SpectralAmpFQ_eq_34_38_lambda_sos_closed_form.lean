-- Prove2me | Theorems.hex_d6.hex_ed.Thm_SpectralAmpFQ_eq_34_38_lambda_sos_closed_form
-- name    : SpectralAmpFQ.eq_34_38_lambda_sos_closed_form
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:54.17582+00:00
-- url     : https://prove2.me/theorems/d6ed9a45-8b70-5d2a-bc24-687ed6962bf6
-- title:
--   Eqs. (34)-(38): $\lambda_{T_{j,w}}=\sqrt{2\pi^2/\Omega^{2/3}}(2^{n_p-1}-1)$ and $\lambda_{\mathrm{SOS}}=\lambda_T+((\eta+Z_{\mathrm{tot}})^2+\eta)\lambda_{\mathrm{out}}$
-- statement:
--   Let $N^{1/3}=2^{n_p}-1$ with $n_p\ge1$, $\Omega>0$, $\eta\ge0$ an integer and $Z_{\mathrm{tot}}$ real. Then
--   $$\lambda_{T_{j,w}}=\sum_{r=0}^{n_p-2}\frac{\sqrt2\pi}{\Omega^{1/3}}2^r=\sqrt{\frac{2\pi^2}{\Omega^{2/3}}}\,(2^{n_p-1}-1)\qquad(34),$$
--   and $\lambda_{\mathrm{SOS}}$, defined by the first line of (38) with $\lambda_{\tilde V_\nu}=\eta+Z_{\mathrm{tot}}$ and $\lambda_{\tilde X_{j,\nu}}=1$, satisfies
--   $$\lambda_{\mathrm{SOS}}=\frac{6\pi^2\eta}{\Omega^{2/3}}(2^{n_p-1}-1)^2+(\eta+Z_{\mathrm{tot}})^2\sum_{\nu\in G_0}C_\nu+\eta\sum_{\nu\in G_0}C_\nu=\lambda_T+\big((\eta+Z_{\mathrm{tot}})^2+\eta\big)\lambda_{\mathrm{out}},$$
--   with $\lambda_T=\frac{3\pi^2}{2}\eta(N^{1/3}-1)^2/\Omega^{2/3}$ (18) and $\lambda_{\mathrm{out}}=\sum_{\nu\in G_0}C_\nu$ (32).
--
--   Differences from the source:
--   - encoding: Σ_{r=0}^{n_p−2} → Finset.range (n_p − 1), empty at n_p = 1; reason: at n_p = 1 both sides are 0 (2^0 − 1 = 0), so no instance changes
--   - encoding: λ_{Ṽ_ν} = η + Z_tot (35), λ_{X̃_{j,ν}} = 1 (36) as separate displays → substituted into the definition lamSOS (first line of (38)); reason: the same quantity
--   - generalization: Z_tot = Σ_ℓ ζ_ℓ, the total (positive) nuclear charge → Z_tot any real number; reason: the identity is algebraic in Z_tot; it specializes to Z_tot = Σ_ℓ ζ_ℓ
-- source:
--   arXiv:2607.15358v1, Eqs. (34)-(38) (normalization factors and closed form of λSOS), p. 6

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (34)-(38) (arXiv:2607.15358v1, p. 6). For `N^{1/3} = 2^{n_p} - 1` (`n_p ≥ 1`), every
`Ω > 0`, every `η` and every total nuclear charge `Z_tot`:
`λ_{T_{j,w}} = Σ_{r=0}^{n_p-2} (√2π/Ω^{1/3}) 2^r = √(2π²/Ω^{2/3}) (2^{n_p-1} - 1)` (34), and
`λ_SOS` (first line of (38), with `λ_{Ṽ_ν} = η + Z_tot`, `λ_{X̃_{j,ν}} = 1`) equals
`(6π²η/Ω^{2/3}) (2^{n_p-1} - 1)² + (η + Z_tot)² Σ_{ν ∈ G₀} C_ν + η Σ_{ν ∈ G₀} C_ν`
`= λ_T + ((η + Z_tot)² + η) λ_out`. -/
theorem eq_34_38_lambda_sos_closed_form (η np : ℕ) (hnp : 1 ≤ np) (Ω : ℝ) (hΩ : 0 < Ω)
    (Ztot : ℝ) :
    lamTjw np Ω = Real.sqrt (2 * Real.pi ^ 2 / Ω ^ ((2 : ℝ) / 3)) * ((2 : ℝ) ^ (np - 1) - 1) ∧
    lamSOS η np Ω Ztot =
      6 * Real.pi ^ 2 * η / Ω ^ ((2 : ℝ) / 3) * ((2 : ℝ) ^ (np - 1) - 1) ^ 2
        + ((η : ℝ) + Ztot) ^ 2 * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν
        + (η : ℝ) * ∑ ν ∈ gridG0 (npGrid np), Cnu Ω ν ∧
    lamSOS η np Ω Ztot =
      lamT η (npGrid np) Ω + (((η : ℝ) + Ztot) ^ 2 + η) * lamOut (npGrid np) Ω := by sorry

end SpectralAmpFQ
