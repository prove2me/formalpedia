-- Prove2me | Theorems.hex_8a.hex_44.Thm_toMatrixOrthonormal_eq_diagonal_eigenvalues
-- name    : toMatrixOrthonormal_eq_diagonal_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:08.985031+00:00
-- url     : https://prove2.me/theorems/8a44c686-5b64-5ea8-bdb0-4bd76f935dda
-- title:
--   to Matrix Orthonormal eq diagonal eigenvalues: to Matrix Orthonormal eq diagonal eigenvalues
-- statement:
--   The to Matrix Orthonormal eq diagonal eigenvalues construction uses the to Matrix Orthonormal eq diagonal eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L150-L166
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L150-L166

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

theorem toMatrixOrthonormal_eq_diagonal_eigenvalues {ℋ : Type u} [Qudit ℋ]
    (X : L ℋ) (hX : X.IsPositive) :
    LinearMap.toMatrixOrthonormal (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl) X
      = Matrix.diagonal (fun i =>
          (((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i) : ℝ) : ℂ)) := by sorry
