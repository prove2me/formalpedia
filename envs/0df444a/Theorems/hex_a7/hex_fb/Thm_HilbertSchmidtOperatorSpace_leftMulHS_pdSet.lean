-- Prove2me | Theorems.hex_a7.hex_fb.Thm_HilbertSchmidtOperatorSpace_leftMulHS_pdSet
-- name    : HilbertSchmidtOperatorSpace.leftMulHS_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:57.840592+00:00
-- url     : https://prove2.me/theorems/a7fb32d2-f48e-5878-b0c6-b8f004941f94
-- title:
--   Hilbert Schmidt Operator Space: left Mul HS pd Set
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the left Mul HS pd Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L382-L403
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L382-L403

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

theorem HilbertSchmidtOperatorSpace.leftMulHS_pdSet [ContinuousFunctionalCalculus ℝ (QuantumState.B ℋ) IsSelfAdjoint]
    [Nontrivial (QuantumState.B ℋ)]
    {A : QuantumState.B ℋ} (hA : A ∈ GeneralizedPerspectiveFunction.pdSet (ℋ := ℋ)) :
    leftMulHS (ℋ := ℋ) A ∈ GeneralizedPerspectiveFunction.pdSet (ℋ := HSOp ℋ) := by sorry
