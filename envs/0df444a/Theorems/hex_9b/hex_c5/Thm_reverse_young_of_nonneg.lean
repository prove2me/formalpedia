-- Prove2me | Theorems.hex_9b.hex_c5.Thm_reverse_young_of_nonneg
-- name    : reverse_young_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:12.635592+00:00
-- url     : https://prove2.me/theorems/9bc502a6-6681-5b84-8d31-d7171a78fe1b
-- title:
--   reverse young of nonneg: reverse young of nonneg
-- statement:
--   Scalar reverse Young inequality for a > 0, b ≥ 0.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L331-L338
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L331-L338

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

theorem reverse_young_of_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {r s : ℝ} (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1)
    (hrs : 1 / r + 1 / s = 1) :
    a ^ r / r + b ^ s / s ≤ a * b := by sorry
