-- Prove2me | Theorems.hex_67.hex_87.Thm_Ad3_LR_B_Ibp_hasFDerivAt_Pm
-- name    : Ad3.LR.B.Ibp.hasFDerivAt_Pm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:11.279059+00:00
-- url     : https://prove2.me/theorems/67873747-3bc9-51a8-a6d9-c057692ba658
-- title:
--   Ibp: has FDeriv At Pm
-- statement:
--   The Ibp construction uses the has FDeriv At Pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealSharpBounds/HasFDerivAtPm.lean#L81-L84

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

theorem Ad3.LR.B.Ibp.hasFDerivAt_Pm (h : M22) (x : Fin 2 → ℝ) :
    HasFDerivAt (Pm h) (LinearMap.toContinuousLinearMap (Lh h)) x := by sorry
