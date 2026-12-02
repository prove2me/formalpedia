-- Prove2me | Theorems.hex_5a.hex_f5.Thm_JensenOperatorInequality_blockOp_smulR
-- name    : JensenOperatorInequality.blockOp_smulR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:20.167327+00:00
-- url     : https://prove2.me/theorems/5af50225-729e-5a55-b63e-848a40bdd22c
-- title:
--   Jensen Operator Inequality: block Op smul R
-- statement:
--   The Jensen Operator Inequality construction uses the block Op smul R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L275-L290
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L275-L290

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

theorem JensenOperatorInequality.blockOp_smulR
    (r : ℝ) (A00 A01 A10 A11 : QuantumState.B ℋ) :
    r • blockOp (ℋ := ℋ) A00 A01 A10 A11 =
      blockOp (ℋ := ℋ) (r • A00) (r • A01) (r • A10) (r • A11) := by sorry
