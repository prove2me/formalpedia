-- Prove2me | Theorems.hex_69.hex_ed.Thm_sum_rpow_eq_of_multiset_map_eq
-- name    : sum_rpow_eq_of_multiset_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:04.760037+00:00
-- url     : https://prove2.me/theorems/69edbf51-6b51-5aa3-a797-159083164bec
-- title:
--   sum rpow eq of multiset map eq: sum rpow eq of multiset map eq
-- statement:
--   The sum rpow eq of multiset map eq construction uses the sum rpow eq of multiset map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L168-L174
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L168-L174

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

theorem sum_rpow_eq_of_multiset_map_eq {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) (p : ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    (∑ i, (f i) ^ p) = ∑ i, (g i) ^ p := by sorry
