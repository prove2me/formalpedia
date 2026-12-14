-- Prove2me | Theorems.hex_66.hex_c3.Thm_SymBreakQGT_theorem_H_6
-- name    : SymBreakQGT.theorem_H_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:12.618493+00:00
-- url     : https://prove2.me/theorems/66c3d456-4964-5c9d-9e93-c7d3878ab515
-- title:
--   Theorem H.6 — interpolated two-constraint factorization criterion via H_i(λ) = λP_i + (1−λ)Q_i
-- statement:
--   **Theorem H.6** (arXiv:2609.11926v3, SM p. 38). For `i = 1, 2` let `P_i`, `Q_i` be positive-definite
--   Hermitian `m_i × m_i` matrices, `C_i ∈ ℂ^{m_i×p}` and `H_i(λ) = λP_i + (1 − λ)Q_i`, `λ ∈ [0, 1]` (H.40).
--   Then: there is `Y ∈ ℂ^{m₂×m₁}` with `Y C₁ = C₂`, `P₂ ≥ Y P₁ Y†` and `Q₂ ≥ Y Q₁ Y†` iff
--   `C₁† H₁(λ)⁻¹ C₁ ≥ C₂† H₂(λ)⁻¹ C₂` for all `λ ∈ [0, 1]`.
--
--   Differences from the source:
--   - encoding: λ ∈ [0, 1] → t ∈ Icc 0 1 (λ renamed); reason: λ is reserved in Lean
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem H.6, SM p. 38 (PDF 48)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem H.6** (arXiv:2609.11926v3, SM p. 38). For `i = 1, 2` let `P_i`, `Q_i` be positive-definite
Hermitian `m_i × m_i` matrices, `C_i ∈ ℂ^{m_i×p}` and `H_i(λ) = λP_i + (1 − λ)Q_i`, `λ ∈ [0, 1]` (H.40).
Then: there is `Y ∈ ℂ^{m₂×m₁}` with `Y C₁ = C₂`, `P₂ ≥ Y P₁ Y†` and `Q₂ ≥ Y Q₁ Y†` iff
`C₁† H₁(λ)⁻¹ C₁ ≥ C₂† H₂(λ)⁻¹ C₂` for all `λ ∈ [0, 1]`. -/
theorem theorem_H_6 {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (P₁ Q₁ : Matrix m₁ m₁ ℂ) (P₂ Q₂ : Matrix m₂ m₂ ℂ)
    (hP₁ : P₁.PosDef) (hQ₁ : Q₁.PosDef) (hP₂ : P₂.PosDef) (hQ₂ : Q₂.PosDef)
    (C₁ : Matrix m₁ p ℂ) (C₂ : Matrix m₂ p ℂ) :
    (∃ Y : Matrix m₂ m₁ ℂ, Y * C₁ = C₂ ∧ (P₂ - Y * P₁ * Yᴴ).PosSemidef ∧
        (Q₂ - Y * Q₁ * Yᴴ).PosSemidef) ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (C₁ᴴ * ((t : ℂ) • P₁ + ((1 - t : ℝ) : ℂ) • Q₁)⁻¹ * C₁ -
          C₂ᴴ * ((t : ℂ) • P₂ + ((1 - t : ℝ) : ℂ) • Q₂)⁻¹ * C₂).PosSemidef := by sorry

end SymBreakQGT
