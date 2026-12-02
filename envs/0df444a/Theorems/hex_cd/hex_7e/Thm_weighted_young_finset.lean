-- Prove2me | Theorems.hex_cd.hex_7e.Thm_weighted_young_finset
-- name    : weighted_young_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:21.695702+00:00
-- url     : https://prove2.me/theorems/cd7e3d6a-75b4-52f5-97cc-4be3183ec0c3
-- title:
--   weighted young finset: weighted young finset
-- statement:
--   The weighted young finset construction uses the weighted young finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L56-L90
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/YoungInequalityLinear.lean#L56-L90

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

theorem weighted_young_finset {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p q : ℝ) (hpq : p.HolderConjugate q)
    (x : ι → ℝ) (y : κ → ℝ) (c : ι → κ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (hc : ∀ i j, 0 ≤ c i j)
    (hrow : ∀ i, (∑ j, c i j) = 1) (hcol : ∀ j, (∑ i, c i j) = 1) :
    (∑ i, ∑ j, x i * y j * c i j)
      ≤ (∑ i, x i ^ p) / p + (∑ j, y j ^ q) / q := by sorry
