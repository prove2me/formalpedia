-- Prove2me | Theorems.hex_4a.hex_17.Thm_TensorCFC_rpow_apply_eigenvector_linear
-- name    : TensorCFC.rpow_apply_eigenvector_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:30.338872+00:00
-- url     : https://prove2.me/theorems/4a1763f1-abc6-5558-947d-3eb38991f53c
-- title:
--   Tensor CFC: rpow apply eigenvector linear
-- statement:
--   The Tensor CFC construction uses the rpow apply eigenvector linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L678-L709
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L678-L709

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
universe u v
variable {ℋ₁ : Type u} {ℋ₂ : Type v} [Qudit ℋ₁] [Qudit ℋ₂]

theorem TensorCFC.rpow_apply_eigenvector_linear {ℋ : Type*} [Qudit ℋ]
    (T : L ℋ) (hT : 0 ≤ T) (p : ℝ) (v : ℋ) (μ : ℝ)
    (hv : T v = (algebraMap ℝ ℂ μ) • v) (hμ : μ ∈ spectrum ℝ T) :
    CFC.rpow T p v = (algebraMap ℝ ℂ (μ ^ p)) • v := by sorry
