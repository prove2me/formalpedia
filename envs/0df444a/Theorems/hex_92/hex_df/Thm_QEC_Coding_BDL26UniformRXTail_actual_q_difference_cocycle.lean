-- Prove2me | Theorems.hex_92.hex_df.Thm_QEC_Coding_BDL26UniformRXTail_actual_q_difference_cocycle
-- name    : QEC.Coding.BDL26UniformRXTail.actual_q_difference_cocycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T09:14:23.400194+00:00
-- url     : https://prove2.me/theorems/92df4689-a31c-4f49-86d5-9ed1f4b6affd
-- title:
--   BDL26 Uniform RXTail: actual q difference cocycle
-- statement:
--   The BDL26 Uniform RXTail construction uses the actual q difference cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformRXTail/Normalization.lean#L202-L211
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformRXTail/Normalization.lean#L202-L211

import Definitions.hex_91.hex_0e.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Input
import Definitions.hex_a3.hex_75.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Normalization
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26UniformRXTail
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26RXDecoderAdapter BDL26ReplacementSupport
open MultiscaleDecoder
open scoped Classical BigOperators
open BDL26DecodingGraph BDL26IndexedDecoder BDL26UniformHistoryObstruction RXCoarseGraining RXCoarseGraining.RXCoarseGrainingData

theorem QEC.Coding.BDL26UniformRXTail.actual_q_difference_cocycle (S : OddScale) (j : Nat)
    (q : (state S (2 * j + 2)).presentation.Q) :
    (tailData S j).contract.rx_local_complexes.cqDelta1 q
      (actualQCorrection S j q + actualQWord S j q) = 0 := by sorry
