-- Prove2me | Theorems.hex_ce.hex_fb.Thm_SpectralAmpFQ_eq_37_spectrum_in_unit_window
-- name    : SpectralAmpFQ.eq_37_spectrum_in_unit_window
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:24.573756+00:00
-- url     : https://prove2.me/theorems/cefb0e77-3414-5124-a190-6102550eb194
-- title:
--   Eq. (37): $0\preceq H+\beta I\preceq\lambda_{\mathrm{SOS}}I$, so $\|2(H+\beta I)/\lambda_{\mathrm{SOS}}-I\|\le1$
-- statement:
--   Let $N^{1/3}=2^{n_p}-1$ ($n_p\ge1$), $\Omega>0$, and let the nuclei have nonnegative charges $\zeta_\ell$ at arbitrary positions $R_\ell$. Put $Z_{\mathrm{tot}}=\sum_\ell\zeta_\ell$ in $\lambda_{\mathrm{SOS}}$. Then
--   $$0\preceq H+\beta\mathbb I\preceq\lambda_{\mathrm{SOS}}\mathbb I .$$
--   Equivalently, when $\lambda_{\mathrm{SOS}}>0$, the operator $2(H+\beta\mathbb I)/\lambda_{\mathrm{SOS}}-\mathbb I$ that the SOSSA block encoding encodes has $\ell^2$ operator norm at most $1$.
--
--   Differences from the source:
--   - reading: "each square is implemented by a single step of oblivious amplitude amplification, which gives a block encoding of 2(H+βI)/λ_SOS − I" → the two-sided spectral bound 0 ⪯ H + βI ⪯ λ_SOS·I, and ‖2(H+βI)/λ_SOS − I‖ ≤ 1 (ℓ² operator norm) when λ_SOS > 0; reason: an operator has a block encoding with normalization 1 exactly when its norm is at most 1; the circuit is not formalized; λ_SOS > 0 only excludes the undefined division
--   - generalization: nuclear charges ζ_ℓ > 0 → ζ_ℓ ≥ 0; reason: the bound ‖Ṽ_ν‖ ≤ η + Z_tot needs only ζ_ℓ ≥ 0; it specializes to positive charges
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
-- source:
--   arXiv:2607.15358v1, Eq. (37) (block encoding of 2(H+βI)/λSOS − I), p. 6

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (37) (arXiv:2607.15358v1, p. 6). For `N^{1/3} = 2^{n_p} - 1`, `Ω > 0` and nonnegative
nuclear charges, `0 ⪯ H + βI ⪯ λ_SOS I` (with `Z_tot = Σ_ℓ ζ_ℓ` in `λ_SOS`); equivalently, when
`λ_SOS > 0`, the operator `2(H + βI)/λ_SOS - I` that the SOSSA block encoding encodes has
`ℓ²`-operator norm at most `1`. -/
theorem eq_37_spectrum_in_unit_window (η np L : ℕ) (hnp : 1 ≤ np) (Ω : ℝ) (hΩ : 0 < Ω)
    (ζ : Fin L → ℝ) (hζ : ∀ ℓ, 0 ≤ ζ ℓ) (R : Fin L → Fin 3 → ℝ) :
    (Ham η (npGrid np) Ω ζ R + ((shiftBeta η (npGrid np) Ω ζ R : ℝ) : ℂ) • 1).PosSemidef ∧
    (((lamSOS η np Ω (∑ ℓ, ζ ℓ) : ℝ) : ℂ) • (1 : Matrix (Reg η (npGrid np)) (Reg η (npGrid np)) ℂ)
        - (Ham η (npGrid np) Ω ζ R + ((shiftBeta η (npGrid np) Ω ζ R : ℝ) : ℂ) • 1)).PosSemidef ∧
    (0 < lamSOS η np Ω (∑ ℓ, ζ ℓ) →
      ‖((2 / lamSOS η np Ω (∑ ℓ, ζ ℓ) : ℝ) : ℂ) •
          (Ham η (npGrid np) Ω ζ R + ((shiftBeta η (npGrid np) Ω ζ R : ℝ) : ℂ) • 1)
        - (1 : Matrix (Reg η (npGrid np)) (Reg η (npGrid np)) ℂ)‖ ≤ 1) := by sorry

end SpectralAmpFQ
