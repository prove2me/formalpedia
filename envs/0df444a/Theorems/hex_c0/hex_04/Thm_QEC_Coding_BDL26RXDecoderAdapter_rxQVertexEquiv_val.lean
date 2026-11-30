-- Prove2me | Theorems.hex_c0.hex_04.Thm_QEC_Coding_BDL26RXDecoderAdapter_rxQVertexEquiv_val
-- name    : QEC.Coding.BDL26RXDecoderAdapter.rxQVertexEquiv_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:10:46.524438+00:00
-- url     : https://prove2.me/theorems/c0047e25-1bce-430d-8803-f63fd00e93f7
-- title:
--   BDL26 RXDecoder Adapter: rx QVertex Equiv val
-- statement:
--   The actual Q-cylinder coordinate has its complete defining physical chart value.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L1781-L1801
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter.lean#L1781-L1801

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
noncomputable section
noncomputable section
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26DecodingGraph BDL26IndexedDecoder MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26RXDecoderAdapter.rxQVertexEquiv_val (S : OddScale) (depth : Nat) (i : StepIndex depth)
    (h : i.val % 2 = 0) (q : (state S i.val).presentation.Q)
    (v : QDoubleCylinderVertex (state S i.val).presentation q S) :
    (rxQVertexEquiv S depth i h q v).val =
      rxPhysicalQEquiv S depth i h (.inr ⟨q,v⟩) := by sorry
