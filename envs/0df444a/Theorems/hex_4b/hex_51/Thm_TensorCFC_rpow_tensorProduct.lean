-- Prove2me | Theorems.hex_4b.hex_51.Thm_TensorCFC_rpow_tensorProduct
-- name    : TensorCFC.rpow_tensorProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:41.617931+00:00
-- url     : https://prove2.me/theorems/4b517224-1e62-57ad-821e-c0847b96b91b
-- title:
--   Tensor CFC: rpow tensor Product
-- statement:
--   `CFC.rpow` distributes over tensor products of positive linear endomorphisms:
--   `(A ⊗ B) ^ p = A ^ p ⊗ B ^ p`. The proof compares the maps on the tensor product
--   of orthonormal eigenbases. Lagrange interpolation on the finite spectra gives the
--   real-power eigenvector formula, reducing the comparison to multiplicativity of scalar
--   real powers on nonnegative eigenvalues.
--
--   Source: arXiv:1306.3142v4, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L728-L774
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L728-L774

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
attribute [local instance] tensorCFCInst tensorNSCInst

theorem TensorCFC.rpow_tensorProduct (A : L ℋ₁) (B : L ℋ₂) (p : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CFC.rpow (TensorProduct.map A B) p = TensorProduct.map (CFC.rpow A p) (CFC.rpow B p) := by sorry
