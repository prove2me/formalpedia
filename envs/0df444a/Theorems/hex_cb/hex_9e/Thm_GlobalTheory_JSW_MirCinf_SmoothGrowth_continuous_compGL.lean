-- Prove2me | Theorems.hex_cb.hex_9e.Thm_GlobalTheory_JSW_MirCinf_SmoothGrowth_continuous_compGL
-- name    : GlobalTheory.JSW.MirCinf.SmoothGrowth.continuous_compGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:18.725213+00:00
-- url     : https://prove2.me/theorems/cb9e5a3e-cc03-5a59-9ccb-355a1b9f156f
-- title:
--   Smooth Growth: continuous comp GL
-- statement:
--   The Smooth Growth construction uses the continuous comp GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsArchimedeanModerateGrowthMatrixSmoothingIntegr.lean#L29-L44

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

theorem GlobalTheory.JSW.MirCinf.SmoothGrowth.continuous_compGL (w : InfinitePlace E) : Continuous (compGL (n := n) w) := by sorry
