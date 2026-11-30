-- Prove2me | Theorems.hex_51.hex_17.Thm_QEC_Coding_BDL26RXActiveErrorTransport_lower_syndrome
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.lower_syndrome
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:50:42.08428+00:00
-- url     : https://prove2.me/theorems/5117aee7-277e-4fd5-8f57-b10a37207266
-- title:
--   BDL26 RXActive Error Transport: lower syndrome
-- statement:
--   The BDL26 RXActive Error Transport construction uses the lower syndrome property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L302-L304
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L302-L304

import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Definitions.hex_16.hex_64.Def_QEC_Coding_FiniteAlternatingConstruction_GraphQuantitativeBounds
import Definitions.hex_dd.hex_85.Def_QEC_Coding_FiniteAlternatingConstruction_RXActiveErrorTransport
import Theorems.hex_f0.hex_5a.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_lower_syndrome
import Theorems.hex_d6.hex_67.Thm_QEC_Coding_BDL26RXQBlockTransport_lower_syndrome
import Theorems.hex_bf.hex_ad.Thm_QEC_Coding_BDL26RXXStarTransport_lower_syndrome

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

theorem QEC.Coding.BDL26RXActiveErrorTransport.lower_syndrome (a b : Upper S depth i) :
    (indexedFamily S depth).coboundary1 i.castSucc (L S depth i h a b)=(coarseSum S depth i h a b).val := by sorry
