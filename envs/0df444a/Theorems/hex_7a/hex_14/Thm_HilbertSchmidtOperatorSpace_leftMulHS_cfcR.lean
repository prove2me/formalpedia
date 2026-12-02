-- Prove2me | Theorems.hex_7a.hex_14.Thm_HilbertSchmidtOperatorSpace_leftMulHS_cfcR
-- name    : HilbertSchmidtOperatorSpace.leftMulHS_cfcR
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:38:59.21717+00:00
-- url     : https://prove2.me/theorems/7a140934-ffb6-5d61-8e88-45ac2d4b3572
-- title:
--   Hilbert Schmidt Operator Space: left Mul HS cfc R
-- statement:
--   The Hilbert Schmidt Operator Space construction uses the left Mul HS cfc R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L574-L590
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/HilbertSchmidtOperatorSpace.lean#L574-L590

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

theorem HilbertSchmidtOperatorSpace.leftMulHS_cfcR
    (f : ℝ → ℝ) (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    leftMulHS (cfcR f A) =
      cfcR f (leftMulHS A) := by sorry
