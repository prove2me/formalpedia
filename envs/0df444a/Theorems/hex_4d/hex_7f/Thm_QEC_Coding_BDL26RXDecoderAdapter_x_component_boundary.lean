-- Prove2me | Theorems.hex_4d.hex_7f.Thm_QEC_Coding_BDL26RXDecoderAdapter_x_component_boundary
-- name    : QEC.Coding.BDL26RXDecoderAdapter.x_component_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:09:39.438608+00:00
-- url     : https://prove2.me/theorems/4d7f220e-d983-4446-a8a4-9151219ff2e8
-- title:
--   BDL26 RXDecoder Adapter: x component boundary
-- statement:
--   The X component has its local boundary and the actual outgoing X-to-Q term.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L696-L711
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L696-L711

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

theorem QEC.Coding.BDL26RXDecoderAdapter.x_component_boundary (h : i.val % 2 = 0)
    (sigma : (indexedFamily S depth).Cochain2 i.succ)
    (x : (state S i.val).presentation.X) :
    (indexedFamily S depth).coboundary1 i.succ (cxComponentTotal (rxData S depth i h) sigma x) =
      fun p => extendWordLinear ((rxLx S depth i h).syndromeRegion x)
        ((rxContract S depth i h).rx_local_complexes.cxDelta1 x
          (restrictWordLinear ((rxLx S depth i h).correctionRegion x)
            (cxComponentTotal (rxData S depth i h) sigma x))) p +
      (rxContract S depth i h).support_decomposition.cxFlow x
        (restrictWordLinear ((rxLx S depth i h).correctionRegion x)
          (cxComponentTotal (rxData S depth i h) sigma x)) p := by sorry
