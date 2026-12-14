-- Prove2me | Theorems.hex_b6.hex_3d.Thm_SymBreakQGT_lemma_J_6
-- name    : SymBreakQGT.lemma_J_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:52.392567+00:00
-- url     : https://prove2.me/theorems/b63d1257-f40c-5af9-aaa6-1468658b7be4
-- title:
--   Lemma J.6 — average-deviation bound under majorization
-- statement:
--   **Lemma J.6** (arXiv:2609.11926v3, SM p. 59). Let `μ ∈ ℝ^m` with `μ₁ ≥ ⋯ ≥ μ_m`,
--   `μ̄ = (1/m) Σ μ_i` and `Δ = max_i |μ_i − μ̄|`. If `y ∈ ℝ^m` satisfies `y₁ ≥ ⋯ ≥ y_m`, `Σ y_i = Σ μ_i`
--   and `Σ_{i≤s} y_i ≤ Σ_{i≤s} μ_i` for `1 ≤ s < m`, then `max_i |y_i − μ̄| ≤ Δ`.
--
--   Differences from the source:
--   - encoding: Δ = max_i |μ_i − μ̄| → ⨆ over Fin m (finite); reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.6, SM p. 59 (PDF 69)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.6** (arXiv:2609.11926v3, SM p. 59). Let `μ ∈ ℝ^m` with `μ₁ ≥ ⋯ ≥ μ_m`,
`μ̄ = (1/m) Σ μ_i` and `Δ = max_i |μ_i − μ̄|`. If `y ∈ ℝ^m` satisfies `y₁ ≥ ⋯ ≥ y_m`, `Σ y_i = Σ μ_i`
and `Σ_{i≤s} y_i ≤ Σ_{i≤s} μ_i` for `1 ≤ s < m`, then `max_i |y_i − μ̄| ≤ Δ`. -/
theorem lemma_J_6 (m : ℕ) (μ y : Fin m → ℝ) (hμ : Antitone μ) (hy : Antitone y)
    (hsum : ∑ i, y i = ∑ i, μ i)
    (hpart : ∀ s : ℕ, 1 ≤ s → s < m →
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < s), y i ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < s), μ i) :
    let μbar : ℝ := (∑ i, μ i) / m
    ∀ i, |y i - μbar| ≤ ⨆ j, |μ j - μbar| := by sorry

end SymBreakQGT
