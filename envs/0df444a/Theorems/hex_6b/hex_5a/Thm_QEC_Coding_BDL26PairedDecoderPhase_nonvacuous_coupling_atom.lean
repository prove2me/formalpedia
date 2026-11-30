-- Prove2me | Theorems.hex_6b.hex_5a.Thm_QEC_Coding_BDL26PairedDecoderPhase_nonvacuous_coupling_atom
-- name    : QEC.Coding.BDL26PairedDecoderPhase.nonvacuous_coupling_atom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T18:30:47.891631+00:00
-- url     : https://prove2.me/theorems/6b5abed0-5c3d-4cef-a6d0-b6dbc6fc1aa3
-- title:
--   BDL26 Paired Decoder Phase: nonvacuous coupling atom
-- statement:
--   Every actual coupling and every actual realizable atom is nonzero.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L475-L478
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/CSSHamiltonian/PairedDecoderPhase.lean#L475-L478

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderPhase
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_27
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_28

theorem QEC.Coding.BDL26PairedDecoderPhase.nonvacuous_coupling_atom (q : Physical S (n + 2)) (axis : CSSDaviesLocality.Axis)
    (s : Visible S n) :
    BDL26CSSDaviesLocality.coupling S (n + 2) q axis ≠ 0 ∧ atom S n s ≠ 0 := by sorry
