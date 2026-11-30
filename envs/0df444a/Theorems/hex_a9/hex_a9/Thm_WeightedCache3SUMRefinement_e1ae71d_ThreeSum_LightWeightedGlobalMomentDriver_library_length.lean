-- Prove2me | Theorems.hex_a9.hex_a9.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalMomentDriver_library_length
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalMomentDriver.library_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T12:15:42.30097+00:00
-- url     : https://prove2.me/theorems/a9a9a954-eb43-41fc-8517-5a1349ba449b
-- title:
--   library_length
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryMomentDriver.lean#L25-L32
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryMomentDriver.lean#L25-L32

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_a7.hex_7b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryMomentSourceProgram
import Definitions.hex_2c.hex_15.Def_Submission_ThreeSum_LightTernaryFixedChannelLoop
import Definitions.hex_74.hex_fc.Def_Submission_ThreeSum_TernaryMomentMatrixInvariant
import Definitions.hex_80.hex_f6.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryMomentDriver
import Theorems.hex_bd.hex_cf.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCountFrontend_library

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalMomentDriver
open Light TernaryMomentSchedule
set_option maxHeartbeats 2000000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalMomentDriver.library_length (xl yl zl xr yr zr : List ℤ) (steps : List (ℕ×ℕ)) :
    (library xl yl zl xr yr zr steps).length=139*steps.length := by sorry
