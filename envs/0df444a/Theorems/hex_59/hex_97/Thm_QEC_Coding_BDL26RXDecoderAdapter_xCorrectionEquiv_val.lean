-- Prove2me | Theorems.hex_59.hex_97.Thm_QEC_Coding_BDL26RXDecoderAdapter_xCorrectionEquiv_val
-- name    : QEC.Coding.BDL26RXDecoderAdapter.xCorrectionEquiv_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T01:53:48.851944+00:00
-- url     : https://prove2.me/theorems/599733b6-8eab-4ab8-aa92-2d72b0df4fa1
-- title:
--   BDL26 RXDecoder Adapter: x Correction Equiv val
-- statement:
--   The BDL26 RXDecoder Adapter construction uses the x Correction Equiv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter/Regions.lean#L128-L130
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXDecoderAdapter/Regions.lean#L128-L130

import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_88.hex_69.Def_QEC_Coding_FiniteAlternatingConstruction_RXStagedRestriction
import Definitions.hex_f1.hex_63.Def_QEC_Coding_FiniteAlternatingConstruction_XLocalWeightCertificates
import Definitions.hex_f4.hex_3d.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Regions
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26DecodingGraph MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26RXDecoderAdapter.xCorrectionEquiv_val (P : TannerSquarePresentation) (S : OddScale)
    (x : P.X) (e : DoubleCylinderEdge P x S) :
    (xCorrectionEquiv P S x e).1 = Sum.inl ⟨x,e⟩ := by sorry

attribute [defeq] QEC.Coding.BDL26RXDecoderAdapter.xCorrectionEquiv_val
