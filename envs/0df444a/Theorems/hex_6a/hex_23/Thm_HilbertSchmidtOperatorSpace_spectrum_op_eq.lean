-- Prove2me | Theorems.hex_6a.hex_23.Thm_HilbertSchmidtOperatorSpace_spectrum_op_eq
-- name    : HilbertSchmidtOperatorSpace.spectrum_op_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:55.381947+00:00
-- url     : https://prove2.me/theorems/6a231e34-1270-5b4e-84c8-edc77099f630
-- title:
--   Hilbert Schmidt Operator Space: spectrum op eq
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the spectrum op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L539-L546
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L539-L546

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
set_option autoImplicit true
open HilbertSchmidtOperatorSpace
open LownerHeinzTheorem
universe u
noncomputable section
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ]
omit [FiniteDimensional ℂ ℋ]

theorem HilbertSchmidtOperatorSpace.spectrum_op_eq [ContinuousFunctionalCalculus ℝ (QuantumState.B ℋ) IsSelfAdjoint]
    [Nontrivial (QuantumState.B ℋ)]
    (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A) :
    spectrum ℝ (MulOpposite.op A : (QuantumState.B ℋ)ᵐᵒᵖ) = spectrum ℝ A := by sorry
