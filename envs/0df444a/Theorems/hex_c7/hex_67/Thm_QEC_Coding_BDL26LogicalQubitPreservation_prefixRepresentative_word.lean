-- Prove2me | Theorems.hex_c7.hex_67.Thm_QEC_Coding_BDL26LogicalQubitPreservation_prefixRepresentative_word
-- name    : QEC.Coding.BDL26LogicalQubitPreservation.prefixRepresentative_word
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T18:48:42.450894+00:00
-- url     : https://prove2.me/theorems/c767853f-e879-434b-92b2-90ec59c0cb1a
-- title:
--   BDL26 Logical Qubit Preservation: prefix Representative word
-- statement:
--   The BDL26 Logical Qubit Preservation construction uses the prefix Representative word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LogicalQubitPreservation.lean#L112-L115
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LogicalQubitPreservation.lean#L112-L115

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26LogicalQubitPreservation.prefixRepresentative_word (S : OddScale) (n : Nat)
    (w : BDL26FiniteCohomology.Cocycle S 0) :
    (prefixRepresentative S n w).1 = BDL26AlternatingCochain.map1 S n w.1 := by sorry
