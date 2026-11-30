-- Prove2me | Theorems.hex_bb.hex_09.Thm_QEC_Coding_BDL26RZPhysicalXStarTransport_composed_syndrome
-- name    : QEC.Coding.BDL26RZPhysicalXStarTransport.composed_syndrome
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T17:17:54.028275+00:00
-- url     : https://prove2.me/theorems/bb095902-4b57-4672-a747-794e67f3f252
-- title:
--   BDL26 RZPhysical XStar Transport: composed syndrome
-- statement:
--   Both original selected map2 images retain the actual twice-coarsened difference.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L886-L909
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L886-L909

import Definitions.hex_02.hex_fb.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalStarTransport
import Definitions.hex_95.hex_ed.Def_QEC_Coding_FiniteAlternatingConstruction_RXPhysicalStarTransport
import Definitions.hex_30.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_HistorySyndromeSensitivity_Snapshots
import Mathlib.Tactic
import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RZPhysicalXStarTransport
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26DecodingGraph BDL26IndexedDecoder BDL26RZLocalReplacement
open BDL26RZMap1CoordinateBridge BDL26ReplacementSupport BDL26LevelTwoDistance
open BDL26ReplacementCochainMaps BDL26RZDecoderAdapter BDL26RZErrorPullback
open BDL26RZFiniteBlockTransport MultiscaleDecoder
open scoped Classical BigOperators
variable (S : OddScale) (depth : Nat) (i : StepIndex depth) (odd : ¬i.val%2=0)

theorem QEC.Coding.BDL26RZPhysicalXStarTransport.composed_syndrome (S : OddScale) (j : Nat) (u : FamilyX S (2*j+4) (topStep j).succ)
    (a b : Upper S (2*j+4) (topStep j))
    (he : Localized S (2*j+4) (topStep j) u a b) :
    (indexedFamily S (2*j+4)).coboundary1 (topStep j).succ
      (((indexedDecoderData S (2*j+4)).selectedMap (topStep j)).map1
        (((indexedDecoderData S (2*j+4)).selectedMap (rxStep j)).map1 (secondLower S j u a b)))=
      ((indexedDecoderData S (2*j+4)).selectedMap (topStep j)).map2
        (((indexedDecoderData S (2*j+4)).selectedMap (rxStep j)).map2
          ((nextOutput S j a).coarse.val+(nextOutput S j b).coarse.val)) := by sorry
