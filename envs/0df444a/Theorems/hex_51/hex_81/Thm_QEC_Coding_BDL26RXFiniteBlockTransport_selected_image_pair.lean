-- Prove2me | Theorems.hex_51.hex_81.Thm_QEC_Coding_BDL26RXFiniteBlockTransport_selected_image_pair
-- name    : QEC.Coding.BDL26RXFiniteBlockTransport.selected_image_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:11:02.01433+00:00
-- url     : https://prove2.me/theorems/51819f42-4d89-4f40-8a97-8962553908b8
-- title:
--   BDL26 RXFinite Block Transport: selected image pair
-- statement:
--   The BDL26 RXFinite Block Transport construction uses the selected image pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L524-L527
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXFiniteBlockTransport.lean#L524-L527

import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Definitions.hex_69.hex_bf.Def_QEC_Coding_FiniteAlternatingConstruction_RXFiniteBlockTransport
import Theorems.hex_8d.hex_80.Thm_QEC_Coding_BDL26RXQBlockTransport_selected_image_pair
import Theorems.hex_f7.hex_ac.Thm_QEC_Coding_BDL26RXXStarTransport_selected_image_pair

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXFiniteBlockTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge BDL26RXXStarTransport MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXFiniteBlockTransport.selected_image_pair (a b : Upper S depth i) (z : ZCoord S i) (copy : Fin 2) :
    ((indexedDecoderData S depth).selectedMap i).map2 (coarseSum S depth i h a b).val
      ((rxData S depth i h).induced.zPairEquiv (z,copy)).val = (coarseSum S depth i h a b).val z := by sorry
