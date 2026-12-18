-- Prove2me | Theorems.hex_5b.hex_a7.Thm_PlaceboDiscontinuity_proposition_1
-- name    : PlaceboDiscontinuity.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:03.105958+00:00
-- url     : https://prove2.me/theorems/5ba7c0db-0477-516f-8cef-11727c6ecc27
-- title:
--   Proposition 1 — estimator equivalence: τ̂_pdd = τ̂^y_rdd − (τ̂^w_rdd)ᵀγ̂₋ (exact, finite sample)
-- statement:
--   Proposition 1 (p. 23). For every sample for which $\hat\Gamma_{\pm,1}$ and $\hat\Psi_{\pm,1}$ are invertible, the estimator (3) equals $\hat\tau^y_{rdd}-(\hat\tau^w_{rdd})^\top\hat\gamma_-$, where $\hat\tau^y_{rdd}=\hat\beta^y_{+,0}-\hat\beta^y_{-,0}$ and $\hat\tau^w_{rdd}=\hat\beta^w_{+,0}-\hat\beta^w_{-,0}$ come from the local linear regressions with weights $\omega_{i,\pm}$, and $\hat\gamma_-=[n^{-1}\sum_i\omega_{i,-}Z_i(W_i^\perp)^\top]^{-1}n^{-1}\sum_i\omega_{i,-}Z_iY_i^\perp$ with $Y^\perp$, $W^\perp$ the residuals of the below-cutoff local linear regressions of $Y$ and $W$ on $(1,(D-d^*)/h)$.
--
--   Differences from the source:
--   - encoding: argmin and first-order-condition definitions of β̂, ν̂ and the inverses in γ̂₋ → closed forms with Mathlib's total matrix inverse, for samples with Γ̂_{±,1} and Ψ̂_{±,1} invertible; reason: the estimator (3) is defined exactly when these systems have unique solutions (Appendix D.2); only undefined samples are excluded
-- source:
--   arXiv:2507.12693v2, Proposition 1, p. 23

import Mathlib
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators

set_option autoImplicit false

open Matrix

namespace PlaceboDiscontinuity

/-- Proposition 1 (estimator equivalence, p. 23). For every sample for which the local linear
design matrices `Γ̂_{±,1}` and the local IV matrices `Ψ̂_{±,1}` are invertible, the estimator (3)
equals `τ̂^y_rdd − (τ̂^w_rdd)ᵀγ̂_−`, and `γ̂_−` equals the residualized local IV coefficient
`[n⁻¹ Σ ω_{i,−} Z_i (W_i^⊥)ᵀ]⁻¹ n⁻¹ Σ ω_{i,−} Z_i Y_i^⊥`, where `Y^⊥`, `W^⊥` are the residuals of the
below-cutoff local linear regressions on `(1, (D − d*)/h)`. -/
theorem proposition_1 {q : ℕ} (T : Tuning) (x : ℕ → Obs q) (n : ℕ)
    (hΓ : ∀ s : Side, IsUnit (T.GammaHat1 s x n).det)
    (hΨ : ∀ s : Side, IsUnit (T.PsiHat1 s x n).det) :
    T.tauHatPdd x n = T.tauHatYRdd x n - T.tauHatWRdd x n ⬝ᵥ T.gammaHat Side.minus x n ∧
    T.gammaHat Side.minus x n = T.gammaTildeMinus x n := by sorry

end PlaceboDiscontinuity
