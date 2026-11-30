-- Prove2me | Theorems.hex_4a.hex_80.Thm_QEC_Coding_BDL26LevelTwoOldXStarEndpoint_oldXLift_parity
-- name    : QEC.Coding.BDL26LevelTwoOldXStarEndpoint.oldXLift_parity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:28:39.186205+00:00
-- url     : https://prove2.me/theorems/4a8061db-2c74-4cff-9c90-1b6e8a70a8a6
-- title:
--   BDL26 Level Two Old XStar Endpoint: old XLift parity
-- statement:
--   The BDL26 Level Two Old XStar Endpoint construction uses the old XLift parity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoOldXStarEndpoint.lean#L490-L493
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LevelTwoOldXStarEndpoint.lean#L490-L493

import Definitions.hex_27.hex_73.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoDecoder
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Mathlib.Tactic
import Definitions.hex_c7.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_LevelTwoOldXStarEndpoint
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LevelTwoOldXStarEndpoint
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open BDL26ReplacementCochainMaps BDL26LevelTwoCode BDL26LevelTwoDistance
open BDL26LevelTwoDecoder BDL26DecodingGraph
open scoped Classical BigOperators
attribute [local instance] QEC.Coding.BDL26LevelTwoOldXStarEndpoint.oldXActualQFintype

theorem QEC.Coding.BDL26LevelTwoOldXStarEndpoint.oldXLift_parity (S : OddScale) (g : Word F (P S).X) :
    rzOldXParity (P S) S (oldXLift S g)=g := by sorry
