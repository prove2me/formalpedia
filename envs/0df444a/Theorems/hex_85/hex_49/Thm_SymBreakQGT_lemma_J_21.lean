-- Prove2me | Theorems.hex_85.hex_49.Thm_SymBreakQGT_lemma_J_21
-- name    : SymBreakQGT.lemma_J_21
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T11:59:08.144346+00:00
-- url     : https://prove2.me/theorems/8549ddfd-c773-5e60-999d-98e5084f611f
-- title:
--   Lemma J.21 — insertion into tensor slots: ‖I_{H_L} ⊗ T ⊗ I_{H_R}‖ = ‖T‖, also after permuting slots
-- statement:
--   **Lemma J.21** (insertion into tensor slots; arXiv:2609.11926v3, SM p. 69). Let
--   `T : U₁ ⊗ ⋯ ⊗ U_r → V` be a linear map between finite-dimensional Hilbert spaces (a matrix
--   `T : ℂ^u → ℂ^v`, `u` indexing the product basis of `U₁ ⊗ ⋯ ⊗ U_r`). For arbitrary nonzero Hilbert
--   spaces `H_L ≅ ℓ²(I_L)`, `H_R ≅ ℓ²(I_R)`, the map `I_{H_L} ⊗ T ⊗ I_{H_R}`,
--   `(ψ)_{(i,a,k)} ↦ Σ_b T_{ab} ψ_{(i,b,k)}`, has operator norm `‖T‖`; the same holds when tensor slots are
--   permuted before or after applying `T` (any relabeling of the product bases by bijections).
--
--   Differences from the source:
--   - encoding: arbitrary nonzero Hilbert spaces H_L, H_R → ℓ²(I_L), ℓ²(I_R) with nonempty index types; reason: every Hilbert space has an orthonormal basis
--   - generalization: tensor slots permuted before or after T → any bijective relabelling of the product bases before and after; reason: slot permutations are such relabellings
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.21, SM p. 69 (PDF 79)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.21** (insertion into tensor slots; arXiv:2609.11926v3, SM p. 69). Let
`T : U₁ ⊗ ⋯ ⊗ U_r → V` be a linear map between finite-dimensional Hilbert spaces (a matrix
`T : ℂ^u → ℂ^v`, `u` indexing the product basis of `U₁ ⊗ ⋯ ⊗ U_r`). For arbitrary nonzero Hilbert
spaces `H_L ≅ ℓ²(I_L)`, `H_R ≅ ℓ²(I_R)`, the map `I_{H_L} ⊗ T ⊗ I_{H_R}`,
`(ψ)_{(i,a,k)} ↦ Σ_b T_{ab} ψ_{(i,b,k)}`, has operator norm `‖T‖`; the same holds when tensor slots are
permuted before or after applying `T` (any relabeling of the product bases by bijections). -/
theorem lemma_J_21 {u v : Type} [Fintype u] [DecidableEq u] [Fintype v] {IL IR : Type}
    [Nonempty IL] [Nonempty IR] (T : Matrix v u ℂ) :
    let A : lp (fun _ : IL × u × IR => ℂ) 2 → (IL × v × IR → ℂ) :=
      fun ψ x => ∑ b, T x.2.1 b * ψ (x.1, b, x.2.2)
    (∀ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
      Memℓp (A ψ) 2 ∧ (∑' x, ‖A ψ x‖ ^ 2) ≤ opNormRect T ^ 2 * ‖ψ‖ ^ 2) ∧
    (∀ c : ℝ, c < opNormRect T → ∃ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
      c ^ 2 * ‖ψ‖ ^ 2 < ∑' x, ‖A ψ x‖ ^ 2) ∧
    (∀ (σ : IL × u × IR ≃ IL × u × IR) (τ : IL × v × IR ≃ IL × v × IR),
      (∀ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
        Memℓp (fun x => A ψ (τ x)) 2 ∧
        (∑' x, ‖A ψ (τ x)‖ ^ 2) ≤ opNormRect T ^ 2 * ∑' x, ‖ψ (σ x)‖ ^ 2) ∧
      ∀ c : ℝ, c < opNormRect T → ∃ ψ : lp (fun _ : IL × u × IR => ℂ) 2,
        c ^ 2 * ∑' x, ‖ψ (σ x)‖ ^ 2 < ∑' x, ‖A ψ (τ x)‖ ^ 2) := by sorry

end SymBreakQGT
