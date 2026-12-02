-- Prove2me | Theorems.hex_8b.hex_4c.Thm_trace_comp_eq_double_sum_eigen_overlap
-- name    : trace_comp_eq_double_sum_eigen_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:20.152173+00:00
-- url     : https://prove2.me/theorems/8b4cf719-6334-5d13-964f-0ba55076c14a
-- title:
--   trace comp eq double sum eigen overlap: trace comp eq double sum eigen overlap
-- statement:
--   The trace comp eq double sum eigen overlap construction uses the trace comp eq double sum eigen overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L244-L272
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L244-L272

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

theorem trace_comp_eq_double_sum_eigen_overlap {ℋ : Type u} [Qudit ℋ]
    (X Y : L ℋ) (hX : X.IsPositive) (hY : Y.IsPositive) :
    Tr (X ∘ₗ Y)
      = ∑ j : Fin (Module.finrank ℂ ℋ),
          ((hY.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl j : ℝ) : ℂ)
            * (∑ i : Fin (Module.finrank ℂ ℋ),
                ((hX.isSymmetric.eigenvalues (n := Module.finrank ℂ ℋ) rfl i : ℝ) : ℂ)
                  * Complex.normSq (inner ℂ
                      (hX.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl i)
                      (hY.isSymmetric.eigenvectorBasis (n := Module.finrank ℂ ℋ) rfl j))) := by sorry
