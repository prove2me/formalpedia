-- Prove2me | Theorems.hex_7d.hex_d0.Thm_QEC_Coding_BDL26UniformRXTail_actual_residual_endpoint
-- name    : QEC.Coding.BDL26UniformRXTail.actual_residual_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T12:59:13.126698+00:00
-- url     : https://prove2.me/theorems/7dd0b4d8-ca17-4743-b7e1-f54f9e6ed50d
-- title:
--   BDL26 Uniform RXTail: actual residual endpoint
-- statement:
--   The BDL26 Uniform RXTail construction uses the actual residual endpoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformRXTail/Normalization.lean#L340-L346
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformRXTail/Normalization.lean#L340-L346

import Definitions.hex_91.hex_0e.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Input
import Definitions.hex_a3.hex_75.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Normalization
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26UniformRXTail
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26RXDecoderAdapter BDL26ReplacementSupport
open MultiscaleDecoder
open scoped Classical BigOperators
open BDL26DecodingGraph BDL26IndexedDecoder BDL26UniformHistoryObstruction RXCoarseGraining RXCoarseGraining.RXCoarseGrainingData

theorem QEC.Coding.BDL26UniformRXTail.actual_residual_endpoint (S : OddScale) (j : Nat)
    (z : (state S (2 * j + 2)).presentation.Z) (b : Fin 2) :
    rxSigmaAfterCq (tailData S j) (lowerSyndrome S j).val
      ((tailData S j).induced.zPairEquiv (z,b)).val =
    (indexedFamily S (2 * j + 4)).coboundary1 (tailIndex j).castSucc (actualConstants S j) z := by sorry
