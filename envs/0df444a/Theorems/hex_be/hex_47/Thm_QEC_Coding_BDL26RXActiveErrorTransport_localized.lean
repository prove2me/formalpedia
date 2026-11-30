-- Prove2me | Theorems.hex_be.hex_47.Thm_QEC_Coding_BDL26RXActiveErrorTransport_localized
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.localized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:04:16.64898+00:00
-- url     : https://prove2.me/theorems/be473693-c2aa-498a-b369-2d9db2767ce6
-- title:
--   BDL26 RXActive Error Transport: localized
-- statement:
--   The BDL26 RXActive Error Transport construction uses the localized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L288-L291
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L288-L291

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

theorem QEC.Coding.BDL26RXActiveErrorTransport.localized (a b : Upper S depth i) :
    BDL26RXFiniteBlockTransport.Localized S depth i h
      (activeX S depth i h (a+b)) (activeQ S depth i h (a+b)) a b := by sorry
