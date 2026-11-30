-- Prove2me | Theorems.hex_58.hex_e1.Thm_QEC_Coding_BDL26TransposedStoppedDecoder_Coordinates_rxDualFace_right_inverse
-- name    : QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates.rxDualFace_right_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:58:42.297808+00:00
-- url     : https://prove2.me/theorems/58e15ca8-2ffc-4105-b81b-8ab6247adfa7
-- title:
--   Coordinates: rx Dual Face right inverse
-- statement:
--   The Coordinates construction uses the rx Dual Face right inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder/Coordinates.lean#L194-L197
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder/Coordinates.lean#L194-L197

import Definitions.hex_d5.hex_df.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Reindex
import Definitions.hex_16.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_RXPresentationCochain
import Definitions.hex_a1.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RZDecoderAdapter
import Definitions.hex_3f.hex_77.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Coordinates
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement hiding Two
open BDL26RZLocalReplacement hiding Two
open BDL26RZMap1CoordinateBridge hiding Two
open BDL26RXDecoderAdapter
open MultiscaleDecoder (BDL26Field)
open scoped Classical BigOperators

theorem QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates.rxDualFace_right_inverse (P : TannerSquarePresentation) (S : OddScale)
    (f : RZFace (transposePresentation P) S) :
    rxDualFace P S ((rxDualFace P S).symm f) = f := by sorry
