-- Prove2me | Theorems.hex_c4.hex_0e.Thm_QEC_Coding_BDL26PairedHistoryQueryCone_rx_component_agreement
-- name    : QEC.Coding.BDL26PairedHistoryQueryCone.rx_component_agreement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T08:04:30.692808+00:00
-- url     : https://prove2.me/theorems/c40e545d-73bb-4556-8125-954833cda43c
-- title:
--   BDL26 Paired History Query Cone: rx component agreement
-- statement:
--   The BDL26 Paired History Query Cone construction uses the rx component agreement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/PairedHistoryQueryCone/LocalReads.lean#L81-L96
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/PairedHistoryQueryCone/LocalReads.lean#L81-L96

import Definitions.hex_79.hex_bb.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Intervals
import Definitions.hex_5d.hex_ff.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_RXQConcreteCoherence
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_11.hex_13.Def_QEC_Coding_FiniteAlternatingConstruction_PairedHistoryQueryCone_LocalReads
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedHistoryQueryCone
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks BDL26HistorySyndromeSensitivity
open BDL26RXDecoderAdapter BDL26RZDecoderAdapter BDL26RXCoarseInfluence
open BDL26RXInfluenceBounds BDL26GraphQuantitativeBounds
open MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)

theorem QEC.Coding.BDL26PairedHistoryQueryCone.rx_component_agreement (h : i.val % 2 = 0) (v : Owners S depth i)
    (s t : Word BDL26Field (FamilyZ S depth i.succ))
    (ha : AgreeOn (rxOwnerRead S depth i h v) s t) :
    (rxLocalComponents (rxData S depth i h)).component v s =
      (rxLocalComponents (rxData S depth i h)).component v t := by sorry
