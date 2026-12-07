-- Prove2me | Theorems.hex_a1.hex_d1.Thm_Ad3_LR_B_Ibp_Pm_apply
-- name    : Ad3.LR.B.Ibp.Pm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:00.205826+00:00
-- url     : https://prove2.me/theorems/a1d1f255-8d88-5ee8-ab62-8416f60cd39f
-- title:
--   Ibp: Pm apply
-- statement:
--   The Ibp construction uses the Pm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L67-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L67-L70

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

theorem Ad3.LR.B.Ibp.Pm_apply (h : M22) (x : Fin 2 → ℝ) (i : Fin 2) :
    Pm h x i 0 = h i 0 ∧ Pm h x i 1 = h i 1 ∧ Pm h x i 2 = (Matrix.of h *ᵥ x) i := by sorry
