-- Prove2me | Theorems.hex_c6.hex_13.Thm_Ad3_LR_B_Ibp_ibp_norm
-- name    : Ad3.LR.B.Ibp.ibp_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:13.079618+00:00
-- url     : https://prove2.me/theorems/c6136c01-7f23-5192-8a00-d27f349659ba
-- title:
--   Ibp: ibp norm
-- statement:
--   The Ibp construction uses the ibp norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L46-L56

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp

theorem Ad3.LR.B.Ibp.ibp_norm (D : ℕ → (Fin 2 → ℝ) → ℂ) (χ : (Fin 2 → ℝ) → ℂ) (v : Fin 2 → ℝ) (a : ℂ)
    (hD : ∀ k, Differentiable ℝ (D k)) (hDv : ∀ k x, fderiv ℝ (D k) x v = D (k + 1) x)
    (hχ : Differentiable ℝ χ) (hχv : ∀ x, fderiv ℝ χ x v = a * χ x) (hχn : ∀ x, ‖χ x‖ = 1)
    (n : ℕ) (hI : ∀ k ≤ n, Integrable (D k)) :
    ‖a‖ ^ n * ‖∫ x, D 0 x * χ x‖ ≤ ∫ x, ‖D n x‖ := by sorry
