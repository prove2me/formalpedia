-- Prove2me | Theorems.hex_63.hex_ac.Thm_QEC_Coding_BDL26RXQEdgePairTransport_localized_cast_zero
-- name    : QEC.Coding.BDL26RXQEdgePairTransport.localized_cast_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T07:29:36.620898+00:00
-- url     : https://prove2.me/theorems/63ac6d58-10e1-4067-a681-50b8b939999b
-- title:
--   BDL26 RXQEdge Pair Transport: localized cast zero
-- statement:
--   The BDL26 RXQEdge Pair Transport construction uses the localized cast zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXQEdgePairTransport.lean#L83-L87
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/RXQEdgePairTransport.lean#L83-L87

import Definitions.hex_b9.hex_38.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_HigherRXFaceTower
import Definitions.hex_55.hex_f1.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RZLocalEdgeTower
import Definitions.hex_ef.hex_b6.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_RXQEdgePairTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXQEdgePairTransport
open MultiscaleDecoder BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open BDL26LocalizedHistoryErrorDescent BDL26CSSHamiltonian BDL26ActualFailureReadout
open BDL26RZMap1CoordinateBridge BDL26RXLocalReplacement BDL26RZLocalReplacement
open BDL26OwnerIncidenceMasks BDL26HistoryLogicalResidual BDL26TannerLocalRegularity
open scoped Classical BigOperators

theorem QEC.Coding.BDL26RXQEdgePairTransport.localized_cast_zero {S : OddScale} {N : Nat} {sigma tau : TopInput S N}
    {a b : LevelIndex N} (hab : a=b) (w : LocalizedWord S N sigma tau a)
    (hw : w.word=0) : (cast (congrArg (LocalizedWord S N sigma tau) hab) w).word=0 := by sorry
