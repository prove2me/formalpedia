-- Prove2me | Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
-- name    : JensenOperatorInequality.blockDiagonal_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:41.110231+00:00
-- url     : https://prove2.me/theorems/b4688ab6-2995-4a40-99aa-cb34c8d3e4ba
-- title:
--   Jensen Operator Inequality: block Diagonal one
-- statement:
--   The Jensen Operator Inequality construction uses the block Diagonal one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L154-L158
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L154-L158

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
omit [CompleteSpace ℋ] [Nontrivial ℋ]

theorem JensenOperatorInequality.blockDiagonal_one :
    blockDiagonal (ℋ := ℋ) (1 : QuantumState.B ℋ) (1 : QuantumState.B ℋ) =
      (1 : QuantumState.B (HSum ℋ)) := by sorry
