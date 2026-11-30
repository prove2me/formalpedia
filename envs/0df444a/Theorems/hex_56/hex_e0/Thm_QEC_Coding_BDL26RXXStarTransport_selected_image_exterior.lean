-- Prove2me | Theorems.hex_56.hex_e0.Thm_QEC_Coding_BDL26RXXStarTransport_selected_image_exterior
-- name    : QEC.Coding.BDL26RXXStarTransport.selected_image_exterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T13:01:11.333624+00:00
-- url     : https://prove2.me/theorems/56e0117f-4c5c-4eb1-a904-3ac7fff10c99
-- title:
--   BDL26 RXXStar Transport: selected image exterior
-- statement:
--   The BDL26 RXXStar Transport construction uses the selected image exterior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L409-L414
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXXStarTransport.lean#L409-L414

import Definitions.hex_34.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport_Geometry
import Definitions.hex_5d.hex_aa.Def_QEC_Coding_FiniteAlternatingConstruction_RXXStarTransport
import Theorems.hex_00.hex_fa.Thm_QEC_Coding_BDL26RXQBlockTransport_selected_image_exterior

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXXStarTransport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RXDecoderAdapter BDL26RXErrorPullback
open BDL26RZMap1CoordinateBridge MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (h : i.val % 2=0)

theorem QEC.Coding.BDL26RXXStarTransport.selected_image_exterior (a b : Upper S depth i) (p : FamilyZ S depth i.succ)
    (hp : p ∉ (rxData S depth i h).zSector) :
    ((indexedDecoderData S depth).selectedMap i).map2 (coarseSum S depth i h a b).val p=0 := by sorry
