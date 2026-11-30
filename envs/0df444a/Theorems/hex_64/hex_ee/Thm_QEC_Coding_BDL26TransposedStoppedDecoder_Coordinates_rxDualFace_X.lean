-- Prove2me | Theorems.hex_64.hex_ee.Thm_QEC_Coding_BDL26TransposedStoppedDecoder_Coordinates_rxDualFace_X
-- name    : QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates.rxDualFace_X
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T08:45:54.479883+00:00
-- url     : https://prove2.me/theorems/64ee4620-bb86-4209-948b-f307f61b2167
-- title:
--   Coordinates: rx Dual Face X
-- statement:
--   Transposing RX retains the exact ordered face's first check endpoint.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder/Coordinates.lean#L231-L235
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TransposedStoppedDecoder/Coordinates.lean#L231-L235

import Definitions.hex_d5.hex_df.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Reindex
import Definitions.hex_16.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_RXPresentationCochain
import Definitions.hex_a1.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RZDecoderAdapter
import Definitions.hex_3f.hex_77.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Coordinates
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

theorem QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates.rxDualFace_X (P : TannerSquarePresentation) (S : OddScale)
    (f : RXFace P S) :
    rzFaceX (transposePresentation P) S (rxDualFace P S f) =
      rxDualX P S (rxFaceZ P S f) := by sorry
