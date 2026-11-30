-- Prove2me | Theorems.hex_c0.hex_86.Thm_QEC_Coding_BDL26UniformRXTail_actualPotential_boundary
-- name    : QEC.Coding.BDL26UniformRXTail.actualPotential_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T09:09:26.741289+00:00
-- url     : https://prove2.me/theorems/c086db9b-e90a-439f-98f4-96df2af4301c
-- title:
--   BDL26 Uniform RXTail: actual Potential boundary
-- statement:
--   The BDL26 Uniform RXTail construction uses the actual Potential boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformRXTail/Normalization.lean#L78-L82
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/OwnerIncidenceMasks/UniformRXTail/Normalization.lean#L78-L82

import Definitions.hex_91.hex_0e.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Input
import Definitions.hex_a3.hex_75.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformRXTail_Normalization
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26UniformRXTail
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26RXDecoderAdapter BDL26ReplacementSupport
open MultiscaleDecoder
open scoped Classical BigOperators
open BDL26DecodingGraph BDL26IndexedDecoder BDL26UniformHistoryObstruction RXCoarseGraining RXCoarseGraining.RXCoarseGrainingData

theorem QEC.Coding.BDL26UniformRXTail.actualPotential_boundary (S : OddScale) (j : Nat)
    (x : (state S (2*j+2)).presentation.X) :
    (tailData S j).contract.rx_local_complexes.cxDelta0 x (actualPotential S j x) =
      restrictWordLinear ((rxLx S (2*j+4) (tailIndex j) (tailIndex_even j)).correctionRegion x)
        (errorAfterX S j) := by sorry
