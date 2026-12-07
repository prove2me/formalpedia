-- Prove2me | Theorems.hex_93.hex_f7.Thm_Ad3_LR_B_Ibp_cov
-- name    : Ad3.LR.B.Ibp.cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:26.847561+00:00
-- url     : https://prove2.me/theorems/93f74150-b4e7-5d14-a16a-e4418f2d1747
-- title:
--   Ibp: cov
-- statement:
--   The Ibp construction uses the cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L100-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L100-L120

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

theorem Ad3.LR.B.Ibp.cov (h : M22) (hdet : (Matrix.of h).det ≠ 0) :
    Integrable (fun x : Fin 2 → ℝ => (1 + ‖Matrix.of h *ᵥ x‖) ^ (-(8 : ℝ))) ∧
    ∫ x : Fin 2 → ℝ, (1 + ‖Matrix.of h *ᵥ x‖) ^ (-(8 : ℝ)) =
      |(Matrix.of h).det|⁻¹ * ∫ y : Fin 2 → ℝ, (1 + ‖y‖) ^ (-(8 : ℝ)) := by sorry
