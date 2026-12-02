-- Prove2me | Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
-- name    : TensorCFC.mem_spectrum_real_of_eigenvector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:07.954376+00:00
-- url     : https://prove2.me/theorems/7c8d1d16-17e2-5397-ab1a-e1462e9802c5
-- title:
--   Tensor CFC: mem spectrum real of eigenvector
-- statement:
--   A real eigenvalue (with nonzero eigenvector) lies in `spectrum ℝ A`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L628-L641
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L628-L641

import Definitions.hex_94.hex_06.Def_Quantum_QuantumMechanics_Channel_Equivalence
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorProduct
open scoped NNReal Polynomial
open TensorCFC
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u

theorem TensorCFC.mem_spectrum_real_of_eigenvector
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : B ℋ} {v : ℋ} {μ : ℝ} (hv0 : v ≠ 0) (hv : A v = (μ : ℂ) • v) :
    μ ∈ spectrum ℝ A := by sorry
