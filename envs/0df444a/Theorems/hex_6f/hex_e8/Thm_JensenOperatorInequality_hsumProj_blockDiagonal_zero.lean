-- Prove2me | Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
-- name    : JensenOperatorInequality.hsumProj_blockDiagonal_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:45:50.175165+00:00
-- url     : https://prove2.me/theorems/6fe8ea12-f2d0-5aef-a69b-ddde13513e0e
-- title:
--   Jensen Operator Inequality: hsum Proj block Diagonal zero
-- statement:
--   The Jensen Operator Inequality construction uses the hsum Proj block Diagonal zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L144-L146
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L144-L146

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

theorem JensenOperatorInequality.hsumProj_blockDiagonal_zero (A B : QuantumState.B ℋ) (z : HSum ℋ) :
    hsumProj ℋ 0 (blockDiagonal A B z) = A (hsumProj ℋ 0 z) := by sorry
