-- Prove2me | Theorems.hex_a0.hex_c9.Thm_LiebAndoTrace_rightMulHS_pdSet
-- name    : LiebAndoTrace.rightMulHS_pdSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:40.416161+00:00
-- url     : https://prove2.me/theorems/a0c96c5c-8551-5c1c-9bc3-b9b3b12e5db1
-- title:
--   Lieb Ando Trace: right Mul HS pd Set
-- statement:
--   The Lieb Ando Trace construction uses the right Mul HS pd Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/HSBridgeCore.lean#L82-L100
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/HSBridgeCore.lean#L82-L100

import Definitions.hex_ff.hex_1f.Def_Quantum_TraceInequality_OperatorGeometricMean
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_b2.hex_1b.Def_Quantum_TraceInequality_LiebAndo_HSBridgeCore
set_option autoImplicit true
open LiebAndoTrace
universe u
open QuantumState LownerHeinzTheorem
open GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace
open OperatorGeometricMean
open Module.End Polynomial
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ] [Nontrivial ℋ]

theorem LiebAndoTrace.rightMulHS_pdSet {A : B ℋ} (hA : A ∈ pdSet (ℋ := ℋ)) :
    rightMulHS (ℋ := ℋ) A ∈ pdSet (ℋ := HSOp ℋ) := by sorry
