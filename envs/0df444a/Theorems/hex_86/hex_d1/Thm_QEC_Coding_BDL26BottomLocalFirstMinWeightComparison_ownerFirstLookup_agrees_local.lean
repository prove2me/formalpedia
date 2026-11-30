-- Prove2me | Theorems.hex_86.hex_d1.Thm_QEC_Coding_BDL26BottomLocalFirstMinWeightComparison_ownerFirstLookup_agrees_local
-- name    : QEC.Coding.BDL26BottomLocalFirstMinWeightComparison.ownerFirstLookup_agrees_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T08:20:31.159102+00:00
-- url     : https://prove2.me/theorems/86d14e83-ae7e-404a-a28e-796beb01875d
-- title:
--   BDL26 Bottom Local First Min Weight Comparison: owner First Lookup agrees local
-- statement:
--   The BDL26 Bottom Local First Min Weight Comparison construction uses the owner First Lookup agrees local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L541-L551
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/BottomLocalFirstMinWeightComparison.lean#L541-L551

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

theorem QEC.Coding.BDL26BottomLocalFirstMinWeightComparison.ownerFirstLookup_agrees_local {E Z : Type} [DecidableEq Z]
    (entries : List E) (syndrome : E → Z) (isLocal : E → Bool)
    (weight : E → Nat) (fallback : E) (sigma : Z)
    (hex : ∃ b ∈ entries, isLocal b = true ∧ syndrome b = sigma) :
    ownerFirstLookup entries syndrome isLocal weight fallback sigma =
      lookup entries syndrome isLocal fallback sigma := by sorry
