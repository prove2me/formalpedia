-- Prove2me | Theorems.hex_59.hex_5f.Thm_QEC_Coding_BDL26FirstReplacementSparseExactness_grid_left
-- name    : QEC.Coding.BDL26FirstReplacementSparseExactness.grid_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T07:15:22.491806+00:00
-- url     : https://prove2.me/theorems/595fa472-5c22-4a96-aa80-3681a105ae90
-- title:
--   BDL26 First Replacement Sparse Exactness: grid left
-- statement:
--   The BDL26 First Replacement Sparse Exactness construction uses the grid left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L266-L283
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L266-L283

import Definitions.hex_6d.hex_0b.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoderZero
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_86.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_BottomLocalFirstMinWeightComparison
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26FirstReplacementSparseExactness
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open scoped Classical BigOperators

theorem QEC.Coding.BDL26FirstReplacementSparseExactness.grid_left (S : OddScale) (large : 16 ≤ S.half) (k : Fin 15) (b : Fin 2) :
    grid S large k b 0=grid S large k 0 0 := by sorry
