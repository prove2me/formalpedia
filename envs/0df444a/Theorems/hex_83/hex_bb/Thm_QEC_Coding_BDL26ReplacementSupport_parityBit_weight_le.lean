-- Prove2me | Theorems.hex_83.hex_bb.Thm_QEC_Coding_BDL26ReplacementSupport_parityBit_weight_le
-- name    : QEC.Coding.BDL26ReplacementSupport.parityBit_weight_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T00:18:34.998407+00:00
-- url     : https://prove2.me/theorems/83bb5fc5-17c0-46cc-842f-6f9dfb5b6993
-- title:
--   BDL26 Replacement Support: parity Bit weight le
-- statement:
--   The BDL26 Replacement Support construction uses the parity Bit weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementSupport.lean#L148-L157
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ReplacementSupport.lean#L148-L157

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

theorem QEC.Coding.BDL26ReplacementSupport.parityBit_weight_le {Coordinate : Type} [Fintype Coordinate]
    (word : Word Field Coordinate) :
    HammingWeight (parityBit word) ≤ HammingWeight word := by sorry
