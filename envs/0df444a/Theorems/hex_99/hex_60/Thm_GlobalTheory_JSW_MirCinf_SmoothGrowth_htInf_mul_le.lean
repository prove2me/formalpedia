-- Prove2me | Theorems.hex_99.hex_60.Thm_GlobalTheory_JSW_MirCinf_SmoothGrowth_htInf_mul_le
-- name    : GlobalTheory.JSW.MirCinf.SmoothGrowth.htInf_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:55:34.29092+00:00
-- url     : https://prove2.me/theorems/99609de6-5741-538f-ae24-7f50a511c916
-- title:
--   Smooth Growth: ht Inf mul le
-- statement:
--   The Smooth Growth construction uses the ht Inf mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L54-L59

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
open GlobalTheory.JSW.MirCinf.SmoothGrowth

theorem GlobalTheory.JSW.MirCinf.SmoothGrowth.htInf_mul_le (g h : GL (Fin n) (Cinf E)) : htInf (g * h) ≤ htInf g * htInf h := by sorry
