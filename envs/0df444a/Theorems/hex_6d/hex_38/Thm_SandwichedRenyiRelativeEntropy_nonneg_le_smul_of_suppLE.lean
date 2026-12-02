-- Prove2me | Theorems.hex_6d.hex_38.Thm_SandwichedRenyiRelativeEntropy_nonneg_le_smul_of_suppLE
-- name    : SandwichedRenyiRelativeEntropy.nonneg_le_smul_of_suppLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:46.46571+00:00
-- url     : https://prove2.me/theorems/6d38d7ed-6474-5bdd-8813-a0a4f499f6b7
-- title:
--   Sandwiched Renyi Relative Entropy: nonneg le smul of supp LE
-- statement:
--   For non-negative `ρ, σ` in finite dimension with `ker σ ≤ ker ρ`, there
--       exists `lam > 0` with `ρ ≤ lam • σ`.
--
--       **Proof**: Case split on `σ = 0` (then `ρ = 0` by `SupportLE`) vs `σ ≠ 0`.
--       For `σ ≠ 0`, use the spectral decomposition of `σ`: let `b` be an orthonormal
--       eigenbasis with eigenvalues `eig i ≥ 0`. Let `S = {i | eig i > 0}` (nonempty
--       since `σ ≠ 0`) and `s_min = min over S of eig`. By `SupportLE`, `ρ` annihilates
--       eigenvectors with zero eigenvalue. Then for any `x`, expanding in the eigenbasis,
--       `re ⟨x, ρ x⟩ ≤ ‖ρ‖ · ∑_{i ∈ S} |⟨b i, x⟩|² ≤ (‖ρ‖ / s_min) ·
--         re ⟨x, σ x⟩`.
--       Hence `ρ ≤ (‖ρ‖ / s_min + 1) • σ`.
--
--       **Status**: Fully proven.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/SupportOrder.lean#L23-L224
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/SupportOrder.lean#L23-L224

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Definitions.hex_00.hex_b7.Def_Quantum_QuantumEntropy_Common_SupportOrder
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.nonneg_le_smul_of_suppLE
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (h : SupportLE ρ σ) :
    ∃ lam > (0 : ℝ), ρ ≤ (lam : ℂ) • σ := by sorry
