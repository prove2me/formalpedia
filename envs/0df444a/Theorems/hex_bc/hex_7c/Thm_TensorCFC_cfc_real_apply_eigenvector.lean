-- Prove2me | Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
-- name    : TensorCFC.cfc_real_apply_eigenvector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:08.518162+00:00
-- url     : https://prove2.me/theorems/bc7cf263-277d-5c66-8029-63b6020da4ef
-- title:
--   Tensor CFC: cfc real apply eigenvector
-- statement:
--   **CFC on an eigenvector (real version).** If `A` is self-adjoint, `A v = μ • v`, and
--       `μ ∈ spectrum ℝ A`, then `cfc f A v = f(μ) • v`. Proof by Lagrange interpolation:
--       a polynomial `q` agreeing with `f` on the (finite) spectrum gives `cfc f A = aeval A q`,
--       and `aeval A q v = q(μ) • v = f(μ) • v`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L593-L613
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/TensorCFCCore.lean#L593-L613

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

theorem TensorCFC.cfc_real_apply_eigenvector
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : B ℋ} (hA : IsSelfAdjoint A) (f : ℝ → ℝ)
    {v : ℋ} {μ : ℝ} (hv : A v = (μ : ℂ) • v) (hμ : μ ∈ spectrum ℝ A) :
    cfc f A v = ((f μ : ℝ) : ℂ) • v := by sorry
