-- Prove2me | Theorems.hex_b0.hex_60.Thm_SymBreakQGT_lemma_H_4
-- name    : SymBreakQGT.lemma_H_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:34.269557+00:00
-- url     : https://prove2.me/theorems/b060bc73-aee6-5316-814a-59635e8b8912
-- title:
--   Lemma H.4 — Douglas' lemma: D₂ = KD₁ with a contraction K iff D₁†D₁ ≥ D₂†D₂
-- statement:
--   **Lemma H.4** (Douglas' lemma; arXiv:2609.11926v3, SM p. 37). For linear operators
--   `D₁ : H → K₁`, `D₂ : H → K₂` between finite-dimensional Hilbert spaces, there is a contraction
--   `K : K₁ → K₂` with `D₂ = K D₁` iff `D₁† D₁ ≥ D₂† D₂`. (A contraction is `‖K‖ ≤ 1`, i.e. `K†K ≤ I`.)
--
--   Differences from the source:
--   - encoding: linear operators between finite-dimensional Hilbert spaces; contraction ‖K‖ ≤ 1 → matrices; contraction as I − K†K ≥ 0; reason: equivalent
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma H.4, SM p. 37 (PDF 47)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma H.4** (Douglas' lemma; arXiv:2609.11926v3, SM p. 37). For linear operators
`D₁ : H → K₁`, `D₂ : H → K₂` between finite-dimensional Hilbert spaces, there is a contraction
`K : K₁ → K₂` with `D₂ = K D₁` iff `D₁† D₁ ≥ D₂† D₂`. (A contraction is `‖K‖ ≤ 1`, i.e. `K†K ≤ I`.) -/
theorem lemma_H_4 {h k₁ k₂ : Type*} [Fintype h] [Fintype k₁] [DecidableEq k₁] [Fintype k₂]
    (D₁ : Matrix k₁ h ℂ) (D₂ : Matrix k₂ h ℂ) :
    (∃ K : Matrix k₂ k₁ ℂ, (1 - Kᴴ * K).PosSemidef ∧ D₂ = K * D₁) ↔
      (D₁ᴴ * D₁ - D₂ᴴ * D₂).PosSemidef := by sorry

end SymBreakQGT
