-- Prove2me | Theorems.hex_59.hex_f3.Thm_QEC_Coding_BDL26BottomLocalFirstMinWeightComparison_comparison_zero
-- name    : QEC.Coding.BDL26BottomLocalFirstMinWeightComparison.comparison_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T06:50:06.218552+00:00
-- url     : https://prove2.me/theorems/59f3385f-c8ae-4269-a611-acce584e85c0
-- title:
--   BDL26 Bottom Local First Min Weight Comparison: comparison zero
-- statement:
--   Zero is still the original first local head, independently of scale size.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L632-L641
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L632-L641

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_86.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_BottomLocalFirstMinWeightComparison
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26BottomLocalFirstMinWeightComparison
open BDL26FiniteTannerSquare BDL26FiniteAlternatingCore BDL26DecodingGraph
open BDL26TannerLocalRegularity BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open BDL26ReplacementCochainMaps BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26LevelTwoDecoder
open scoped BigOperators

theorem QEC.Coding.BDL26BottomLocalFirstMinWeightComparison.comparison_zero (S : OddScale) : ownerFirstMinWeightFallback S 0 = 0 := by sorry
