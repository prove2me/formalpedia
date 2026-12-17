-- Prove2me | Theorems.hex_48.hex_d1.Thm_DownstreamSwap_corollary_1
-- name    : DownstreamSwap.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:56.544165+00:00
-- url     : https://prove2.me/theorems/48d1a32a-39c9-5e88-8660-1daff7ee2baf
-- title:
--   Corollary 1 — $\mathbb E[\mathrm{MDSR}(2T)]\le C_dT^{1-\delta}$ on the simplex implies $\mathbb E[\mathrm{ECE}]\le\sqrt{2dC_d}\,T^{1-\delta/2}$
-- statement:
--   Let $d\ge1$, $T\ge1$, $C_d,\delta\in\mathbb R$, and let $\mu$ be any probability law of the transcript $\pi_T$ concentrated on transcripts in $\Delta_d$ (for instance the law produced by a forecasting algorithm against an adversary). If $\mathbb E_\mu[\mathrm{MDSR}_{\pi_T}(2T)]\le C_dT^{1-\delta}$ then $\mathbb E_\mu[\mathrm{ECE}(\pi_T)]\le\sqrt{2dC_d}\;T^{1-\delta/2}$.
--
--   Differences from the source:
--   - generalization: transcripts produced by a forecasting algorithm → any probability law μ on transcripts concentrated on Δ_d; reason: every forecaster–adversary pair produces such a law, so the Lean statement specializes to the paper's
--   - encoding: E[MDSR_{π_T}(2T)] and E[ECE(π_T)] → lower Lebesgue integrals ∫⁻ ofReal(·) dμ; the hypothesis compares with ofReal(C_d T^{1−δ}), the conclusion with ofReal(√(2dC_d) T^{1−δ/2}); reason: equal to the expectations for measurable functions (both quantities are nonnegative on Δ_d); no measurability of MDSR is assumed and the lower integral never makes the hypothesis stronger
--   - generalization: δ > 0 an exponent and C_d a constant → δ and C_d arbitrary reals; Δ_d = stdSimplex ℝ (Fin d), d ≥ 1, T ≥ 1; reason: for δ > 0 and C_d ≥ 0 this is the printed corollary, and the inference holds for every real δ and C_d (for C_d < 0 the hypothesis says the lower integral of MDSR is 0 and the conclusion that the lower integral of ECE is 0)
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Corollary 1, p. 17

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model
import Definitions.hex_1e.hex_f6.Def_DownstreamSwap_Calibration

namespace DownstreamSwap

open MeasureTheory

/-- **Corollary 1** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Corollary 1, p. 17). Suppose a forecasting algorithm produces transcripts
`π_T` satisfying the guarantee `E[MDSR_{π_T}(2T)] ≤ C_d T^{1−δ}`; then also
`E[ECE(π_T)] ≤ √(2 d C_d) · T^{1−δ/2}`.

**Formalization Note.**
* The prediction space is `Δ_d = stdSimplex ℝ (Fin d)` (Section 4, Lemma 8), `d ≥ 1`, `T ≥ 1`.
* "Transcripts produced by a forecasting algorithm" is any probability law `μ` of the transcript
  concentrated on transcripts in `Δ_d` (every forecaster–adversary pair yields one). `δ` is a real
  exponent and `C_d` a real constant.
* Expectations are lower Lebesgue integrals of `ENNReal.ofReal` of the (nonnegative) quantities.
  For measurable functions this is the expectation; no measurability of `MDSR` (a supremum over
  uncountably many agents) is assumed, and with the lower integral the hypothesis is never
  stronger than `E[MDSR] ≤ C_d T^{1−δ}`. `ECE` is a finite combination of measurable maps.
-/
theorem corollary_1 (d T : ℕ) (hd : 1 ≤ d) [NeZero T] (Cd δ : ℝ)
    (μ : Measure (Fin T → (Fin d → ℝ) × (Fin d → ℝ))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ π ∂μ, ∀ t, (π t).1 ∈ stdSimplex ℝ (Fin d) ∧ (π t).2 ∈ stdSimplex ℝ (Fin d))
    (hMDSR : ∫⁻ π, ENNReal.ofReal (mdsr (stdSimplex ℝ (Fin d)) (2 * T) π) ∂μ ≤
      ENNReal.ofReal (Cd * (T : ℝ) ^ (1 - δ))) :
    ∫⁻ π, ENNReal.ofReal (ece π) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (2 * d * Cd) * (T : ℝ) ^ (1 - δ / 2)) := by sorry

end DownstreamSwap
