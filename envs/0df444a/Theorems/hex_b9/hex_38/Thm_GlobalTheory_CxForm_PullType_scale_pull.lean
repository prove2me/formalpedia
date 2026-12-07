-- Prove2me | Theorems.hex_b9.hex_38.Thm_GlobalTheory_CxForm_PullType_scale_pull
-- name    : GlobalTheory.CxForm.PullType.scale_pull
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:18:32.396469+00:00
-- url     : https://prove2.me/theorems/b9386649-04a4-55b2-b292-41123babd51f
-- title:
--   Pull Type: scale pull
-- statement:
--   The Pull Type construction uses the scale pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesFormType.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesFormType.lean#L71-L75

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_ee.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesFormType
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.PullType
variable {n m : ℕ}

theorem GlobalTheory.CxForm.PullType.scale_pull (L : V n →L[ℂ] V m) (s t : ℂ) (α : Alt m) :
    scale n s t (pull L α) = pull L (scale m s t α) := by sorry
