-- Prove2me | Theorems.hex_81.hex_81.Thm_Ad3_LR_B_Ibp_ibp_iter
-- name    : Ad3.LR.B.Ibp.ibp_iter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:19.27752+00:00
-- url     : https://prove2.me/theorems/81818d01-ed8b-5dc3-b62b-eeb7be04b0ca
-- title:
--   Ibp: ibp iter
-- statement:
--   The Ibp construction uses the ibp iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L11-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L11-L44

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

theorem Ad3.LR.B.Ibp.ibp_iter (D : ℕ → (Fin 2 → ℝ) → ℂ) (χ : (Fin 2 → ℝ) → ℂ) (v : Fin 2 → ℝ) (a : ℂ)
    (hD : ∀ k, Differentiable ℝ (D k)) (hDv : ∀ k x, fderiv ℝ (D k) x v = D (k + 1) x)
    (hχ : Differentiable ℝ χ) (hχv : ∀ x, fderiv ℝ χ x v = a * χ x) (hχn : ∀ x, ‖χ x‖ = 1) :
    ∀ n : ℕ, (∀ k ≤ n, Integrable (D k)) →
      a ^ n * ∫ x, D 0 x * χ x = (-1) ^ n * ∫ x, D n x * χ x := by sorry
