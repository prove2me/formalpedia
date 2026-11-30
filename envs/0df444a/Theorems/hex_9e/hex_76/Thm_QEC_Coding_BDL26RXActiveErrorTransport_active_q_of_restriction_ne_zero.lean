-- Prove2me | Theorems.hex_9e.hex_76.Thm_QEC_Coding_BDL26RXActiveErrorTransport_active_q_of_restriction_ne_zero
-- name    : QEC.Coding.BDL26RXActiveErrorTransport.active_q_of_restriction_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:37:28.476633+00:00
-- url     : https://prove2.me/theorems/9e763d09-8231-4bb0-b5ef-422e6a2234e7
-- title:
--   BDL26 RXActive Error Transport: active q of restriction ne zero
-- statement:
--   The BDL26 RXActive Error Transport construction uses the active q of restriction ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L100-L104
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXActiveErrorTransport.lean#L100-L104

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

theorem QEC.Coding.BDL26RXActiveErrorTransport.active_q_of_restriction_ne_zero (E : Upper S depth i) (q : QCoord S i)
    (hn : restrictWordLinear ((rxLq S depth i h).correctionRegion q) E≠0) :
    q ∈ activeQ S depth i h E := by sorry
