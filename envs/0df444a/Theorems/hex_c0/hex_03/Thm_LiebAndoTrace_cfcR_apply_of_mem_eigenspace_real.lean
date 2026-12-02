-- Prove2me | Theorems.hex_c0.hex_03.Thm_LiebAndoTrace_cfcR_apply_of_mem_eigenspace_real
-- name    : LiebAndoTrace.cfcR_apply_of_mem_eigenspace_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:39:04.194214+00:00
-- url     : https://prove2.me/theorems/c0034911-2a61-59a9-9d28-636df68f8275
-- title:
--   Lieb Ando Trace: cfc R apply of mem eigenspace real
-- statement:
--   The Lieb Ando Trace construction uses the cfc R apply of mem eigenspace real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/HSBridgeCore.lean#L208-L262
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LiebAndo/HSBridgeCore.lean#L208-L262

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
attribute [gcongr] phiK_mono

theorem LiebAndoTrace.cfcR_apply_of_mem_eigenspace_real
    {𝓚 : Type*} [NormedAddCommGroup 𝓚] [InnerProductSpace ℂ 𝓚] [CompleteSpace 𝓚]
    [FiniteDimensional ℂ 𝓚]
    [ContinuousFunctionalCalculus ℝ (B 𝓚) IsSelfAdjoint]
    (f : ℝ → ℝ) {T : B 𝓚} (hT : IsSelfAdjoint T) {r : ℝ} {x : 𝓚}
    (hx : T x = (r : ℂ) • x) :
    cfcR (ℋ := 𝓚) f T x = (f r : ℂ) • x := by sorry
