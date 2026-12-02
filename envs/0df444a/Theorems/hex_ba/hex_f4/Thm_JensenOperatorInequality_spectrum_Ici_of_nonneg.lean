-- Prove2me | Theorems.hex_ba.hex_f4.Thm_JensenOperatorInequality_spectrum_Ici_of_nonneg
-- name    : JensenOperatorInequality.spectrum_Ici_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:39.285155+00:00
-- url     : https://prove2.me/theorems/baf4d818-170c-5ec3-9a40-cf0fb7d4c60a
-- title:
--   Jensen Operator Inequality: spectrum Ici of nonneg
-- statement:
--   The Jensen Operator Inequality construction uses the spectrum Ici of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L402-L406
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/BlockDiagonal.lean#L402-L406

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
attribute [local instance] JensenOperatorInequality._p2m_local_instance_fbfd7f1d3a_306
omit [Nontrivial ℋ]

theorem JensenOperatorInequality.spectrum_Ici_of_nonneg {A : QuantumState.B ℋ} (hA0 : (0 : QuantumState.B ℋ) ≤ A) :
    spectrum ℝ A ⊆ Set.Ici (0 : ℝ) := by sorry
