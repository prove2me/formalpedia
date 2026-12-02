-- Prove2me | Theorems.hex_72.hex_ec.Thm_pos_eigenvalues_of_isPositive_of_isUnit
-- name    : pos_eigenvalues_of_isPositive_of_isUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:20.917179+00:00
-- url     : https://prove2.me/theorems/72ec67c5-844b-503a-990f-083d4ae69040
-- title:
--   pos eigenvalues of is Positive of is Unit: pos eigenvalues of is Positive of is Unit
-- statement:
--   Strictly positive eigenvalues for positive definite operators.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L381-L404
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L381-L404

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

theorem pos_eigenvalues_of_isPositive_of_isUnit {ℋ : Type u} [Qudit ℋ]
    (X : L ℋ) (hX : X.IsPositive) (hX_unit : IsUnit X) :
    ∀ i, 0 < hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i := by sorry
