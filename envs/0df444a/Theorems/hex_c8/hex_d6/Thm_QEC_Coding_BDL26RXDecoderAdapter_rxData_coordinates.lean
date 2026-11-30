-- Prove2me | Theorems.hex_c8.hex_d6.Thm_QEC_Coding_BDL26RXDecoderAdapter_rxData_coordinates
-- name    : QEC.Coding.BDL26RXDecoderAdapter.rxData_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:04:14.998482+00:00
-- url     : https://prove2.me/theorems/c8d63ec2-0fa7-43f8-b2bf-a99e75e4519a
-- title:
--   BDL26 RXDecoder Adapter: rx Data coordinates
-- statement:
--   Every region is the actual owner fibre, up to the defining successor cast.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L868-L882
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L868-L882

import Definitions.hex_4b.hex_e9.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Decomposition
import Definitions.hex_81.hex_78.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Coordinates
import Definitions.hex_bc.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Flow
import Definitions.hex_86.hex_21.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Lifts
import Definitions.hex_b8.hex_44.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Representative
import Definitions.hex_e5.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Graph
import Definitions.hex_19.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Sectors
import Definitions.hex_3f.hex_b2.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Induced
import Definitions.hex_ad.hex_3c.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Budgets
import Definitions.hex_b7.hex_5a.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_LocalComplexes
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_24.hex_72.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph BDL26AlternatingCochain MultiscaleDecoder RXCoarseGraining
open BDL26RZMap1CoordinateBridge (tannerCoboundary0 tannerCoboundary1)
open scoped Classical BigOperators
open BDL26IndexedDecoder BDL26AlternatingCochain
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
open RXCoarseGrainingData

theorem QEC.Coding.BDL26RXDecoderAdapter.rxData_coordinates (h : i.val % 2 = 0) :
    HEq (rxLx S depth i h).syndromeRegion (localX (state S i.val).presentation S).syndromeRegion ∧
    HEq (rxLx S depth i h).correctionRegion (localX (state S i.val).presentation S).correctionRegion ∧
    HEq (rxLq S depth i h).syndromeRegion (localQ (state S i.val).presentation S).syndromeRegion ∧
    HEq (rxLq S depth i h).correctionRegion (localQ (state S i.val).presentation S).correctionRegion ∧
    HEq (rxLz S depth i h).syndromeRegion (localZ (state S i.val).presentation S).syndromeRegion ∧
    HEq (rxLz S depth i h).correctionRegion (localZ (state S i.val).presentation S).correctionRegion ∧
    HEq (rxData S depth i h).topCenter (topCenter (state S i.val).presentation S) ∧
    HEq (correctionOwnerAt S depth i h)
      (fun p => (vertexEquiv (state S i.val).presentation).symm
        (rxCorrectionOwner (state S i.val).presentation S p)) := by sorry
