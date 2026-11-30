-- Prove2me | Theorems.hex_be.hex_eb.Thm_QEC_Coding_BDL26RXActiveErrorTransport_weight_chain
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.weight_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T10:55:31.864495+00:00
-- url     : https://prove2.me/theorems/beebcf1d-0045-44e9-8fe1-986bbabe06f5
-- title:
--   BDL26 RXActive Error Transport: weight chain
-- statement:
--   The BDL26 RXActive Error Transport construction uses the weight chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L381-L392
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L381-L392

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

theorem QEC.Coding.BDL26RXActiveErrorTransport.weight_chain (a b : Upper S depth i) :
    HammingWeight (L S depth i h a b) ≤ (N S depth i h a b).card ∧
      (N S depth i h a b).card ≤ (activeQ S depth i h (a+b)).card+
        ∑ x ∈ activeX S depth i h (a+b), (incidentQ S depth i x).card ∧
      (activeQ S depth i h (a+b)).card+∑ x ∈ activeX S depth i h (a+b), (incidentQ S depth i x).card ≤
        (activeQ S depth i h (a+b)).card+7*(activeX S depth i h (a+b)).card ∧
      (activeQ S depth i h (a+b)).card+7*(activeX S depth i h (a+b)).card ≤
        7*((activeX S depth i h (a+b)).card+(activeQ S depth i h (a+b)).card) ∧
      7*((activeX S depth i h (a+b)).card+(activeQ S depth i h (a+b)).card) ≤ 7*HammingWeight (a+b) := by sorry
