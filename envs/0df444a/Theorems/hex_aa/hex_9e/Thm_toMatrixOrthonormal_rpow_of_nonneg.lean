-- Prove2me | Theorems.hex_aa.hex_9e.Thm_toMatrixOrthonormal_rpow_of_nonneg
-- name    : toMatrixOrthonormal_rpow_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:23.438536+00:00
-- url     : https://prove2.me/theorems/aa9e9394-3aa6-5525-988e-23d54eff75f4
-- title:
--   to Matrix Orthonormal rpow of nonneg: to Matrix Orthonormal rpow of nonneg
-- statement:
--   Orthonormal matrix coordinates preserve real powers of nonnegative endomorphisms.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L409-L428
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L409-L428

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

theorem toMatrixOrthonormal_rpow_of_nonneg {ℋ : Type u} [Qudit ℋ]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ ℋ)) ℂ ℋ)
    (X : L ℋ) (hX : 0 ≤ X) (p : ℝ) :
    LinearMap.toMatrixOrthonormal b (CFC.rpow X p) =
      CFC.rpow (LinearMap.toMatrixOrthonormal b X) p := by sorry
