-- Prove2me | Theorems.hex_70.hex_06.Thm_trace_comp_eq_sum_eigen_right
-- name    : trace_comp_eq_sum_eigen_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:23.908885+00:00
-- url     : https://prove2.me/theorems/70062e85-4b19-54e0-b9c0-a74bc64121fb
-- title:
--   trace comp eq sum eigen right: trace comp eq sum eigen right
-- statement:
--   The trace comp eq sum eigen right construction uses the trace comp eq sum eigen right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L92-L115
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L92-L115

import Definitions.hex_dd.hex_8f.Def_Quantum_QuantumMechanics_QuantumChannelCore
import Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator
universe u
attribute [local instance] matrixStarRingOfRing
attribute [local instance] matrixNonnegSpectrumClassOfRing

theorem trace_comp_eq_sum_eigen_right {ℋ : Type u} [Qudit ℋ] (X Y : L ℋ) (hY : Y.IsPositive) :
    Tr (X ∘ₗ Y)
      = ∑ i : Fin (Module.finrank ℂ ℋ),
          ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
            * inner ℂ
                (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)
                (X (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)) := by sorry
