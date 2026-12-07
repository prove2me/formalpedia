-- Prove2me | Theorems.hex_a5.hex_08.Thm_GlobalTheory_T_pullback_preserves_real_form
-- name    : GlobalTheory.T.pullback_preserves_real_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:21:32.168482+00:00
-- url     : https://prove2.me/theorems/a508c311-45d6-5f89-81a1-17edc88c64f6
-- title:
--   T: pullback preserves real form
-- statement:
--   The T construction uses the pullback preserves real form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealFormStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealFormStatement.lean#L9-L10

import Mathlib
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_a3.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealFormStatement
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
open GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pullback_preserves_real_form : ∀ (n m : ℕ) (L : V n →L[ℂ] V m) (α : Alt m), IsReal α → IsReal (pull L α) := by sorry
