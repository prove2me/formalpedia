-- Prove2me | Theorems.hex_86.hex_75.Thm_matrix_trace_rpow_eq_sum_eigenvalues
-- name    : matrix_trace_rpow_eq_sum_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:04.374948+00:00
-- url     : https://prove2.me/theorems/8675c42d-766b-5cbf-a9bd-8d520ae757b4
-- title:
--   matrix trace rpow eq sum eigenvalues: matrix trace rpow eq sum eigenvalues
-- statement:
--   The matrix trace rpow eq sum eigenvalues construction uses the matrix trace rpow eq sum eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L123-L148
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L123-L148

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

theorem matrix_trace_rpow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hA0 : 0 ≤ A) (p : ℝ) :
    Matrix.trace (CFC.rpow A p)
      = ∑ i, (((hA.eigenvalues i) ^ p : ℝ) : ℂ) := by sorry
