-- Prove2me | Theorems.hex_8a.hex_e9.Thm_trace_reverse_young_inequality
-- name    : trace_reverse_young_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:51:21.445195+00:00
-- url     : https://prove2.me/theorems/8ae95e22-78d4-5cd4-9710-e1c5d9be2e73
-- title:
--   trace reverse young inequality: trace reverse young inequality
-- statement:
--   Reverse trace Young inequality on linear endomorphisms: for `r < 0`, `s ∈ (0, 1)`,
--   `1/r + 1/s = 1`, `M` positive definite and `N` positive semidefinite,
--   `Tr (M ^ r) / r + Tr (N ^ s) / s ≤ Tr (M * N)`. The proof expands the product trace
--   in orthonormal eigenbases and applies scalar reverse Young with squared basis overlaps
--   as weights. Invertibility makes the eigenvalues of `M` strictly positive; matrix
--   coordinates identify the traces of real powers with sums of powers of the eigenvalues.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L532-L607
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L532-L607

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

theorem trace_reverse_young_inequality {ℋ : Type u} [Qudit ℋ] {r s : ℝ}
    (hr : r < 0) (hs0 : 0 < s) (hs1 : s < 1) (hrs : 1 / r + 1 / s = 1)
    (M N : L ℋ) (hM : M.IsPositive) (hM_unit : IsUnit M) (hN : N.IsPositive) :
    Tr (CFC.rpow M r) / r + Tr (CFC.rpow N s) / s ≤ Tr (M * N) := by sorry
