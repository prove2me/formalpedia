-- Prove2me | Theorems.hex_b7.hex_80.Thm_QEC_Coding_BDL26ReplacementSupport_rxSyndrome_partition
-- name    : QEC.Coding.BDL26ReplacementSupport.rxSyndrome_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T00:56:56.74884+00:00
-- url     : https://prove2.me/theorems/b7805403-f141-49e4-8dd9-fe2ff8d74312
-- title:
--   BDL26 Replacement Support: rx Syndrome partition
-- statement:
--   The BDL26 Replacement Support construction uses the rx Syndrome partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementSupport.lean#L119-L123
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementSupport.lean#L119-L123

import Definitions.hex_89.hex_19.Def_QEC_Coding_FiniteAlternatingConstruction_RZCoordinateBridge
import Definitions.hex_bc.hex_f7.Def_QEC_Coding_FiniteAlternatingConstruction_QLocalWeight
import Definitions.hex_53.hex_5d.Def_QEC_Coding_FourDimensionalToricCode_Decoder_RXLocalCleaning
import Definitions.hex_cd.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementSupport
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementSupport
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26RZMap1CoordinateBridge
open MultiscaleDecoder
open scoped BigOperators Classical

theorem QEC.Coding.BDL26ReplacementSupport.rxSyndrome_partition (P : TannerSquarePresentation) (S : OddScale)
    (word : Word Field (RX2 P S)) :
    (∑ v : Vertex P, fiberPart (rxSyndromeOwner P S) v word) = word := by sorry
