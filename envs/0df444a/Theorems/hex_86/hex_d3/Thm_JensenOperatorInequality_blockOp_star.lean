-- Prove2me | Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
-- name    : JensenOperatorInequality.blockOp_star
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:03.006601+00:00
-- url     : https://prove2.me/theorems/86d3c8fb-32e7-5e58-8bca-abce6cbaa2e2
-- title:
--   Jensen Operator Inequality: block Op star
-- statement:
--   The Jensen Operator Inequality construction uses the block Op star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L231-L239
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L231-L239

import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
set_option autoImplicit true
open JensenOperatorInequality
universe u
open LownerHeinzTheorem
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_46
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_47
omit [Nontrivial ℋ]

theorem JensenOperatorInequality.blockOp_star (A00 A01 A10 A11 : QuantumState.B ℋ) :
    star (blockOp (ℋ := ℋ) A00 A01 A10 A11) =
      blockOp (ℋ := ℋ) (star A00) (star A10) (star A01) (star A11) := by sorry
