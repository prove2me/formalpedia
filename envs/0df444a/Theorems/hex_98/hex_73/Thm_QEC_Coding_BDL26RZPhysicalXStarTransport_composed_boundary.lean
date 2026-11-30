-- Prove2me | Theorems.hex_98.hex_73.Thm_QEC_Coding_BDL26RZPhysicalXStarTransport_composed_boundary
-- name    : QEC.Coding.BDL26RZPhysicalXStarTransport.composed_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T16:47:10.111871+00:00
-- url     : https://prove2.me/theorems/987395b2-eac6-48cb-83d4-9571940c049e
-- title:
--   BDL26 RZPhysical XStar Transport: composed boundary
-- statement:
--   Actual cochain compatibility transports the FULL q, not just its boundary support.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L822-L832
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RZPhysicalXStarTransport.lean#L822-L832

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

theorem QEC.Coding.BDL26RZPhysicalXStarTransport.composed_boundary (S : OddScale) (j : Nat) (u : FamilyX S (2*j+4) (topStep j).succ)
    (a b : Upper S (2*j+4) (topStep j)) (p : Potential S (2*j+4) (topStep j)) :
    (indexedFamily S (2*j+4)).coboundary0 (topStep j).succ (composedPotential S j u a b p)=
      (indexedFamily S (2*j+4)).coboundary0 (topStep j).succ p+
      ((indexedDecoderData S (2*j+4)).selectedMap (topStep j)).map1
        ((indexedFamily S (2*j+4)).coboundary0 (rxStep j).succ (secondPotential S j u a b)) := by sorry
