-- Prove2me | Theorems.hex_64.hex_e7.Thm_QEC_Coding_BDL26RXActiveErrorTransport_lower_weight_le_sharp
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.lower_weight_le_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:27:16.885199+00:00
-- url     : https://prove2.me/theorems/64e7a1d2-a559-4c3c-82c9-6b56feb2d030
-- title:
--   BDL26 RXActive Error Transport: lower weight le sharp
-- statement:
--   The BDL26 RXActive Error Transport construction uses the lower weight le sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L368-L371
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L368-L371

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_dd.hex_85.Def_QEC_Coding_FiniteAlternatingConstruction_RXActiveErrorTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXActiveErrorTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open BDL26BoundedValence BDL26GraphQuantitativeBounds
open scoped BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXActiveErrorTransport.lower_weight_le_sharp (a b : Upper S depth i) :
    HammingWeight (L S depth i h a b) ≤ (activeQ S depth i h (a+b)).card +
      ∑ x ∈ activeX S depth i h (a+b), (incidentQ S depth i x).card := by sorry
