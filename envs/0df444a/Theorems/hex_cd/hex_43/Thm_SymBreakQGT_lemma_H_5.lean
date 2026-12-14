-- Prove2me | Theorems.hex_cd.hex_43.Thm_SymBreakQGT_lemma_H_5
-- name    : SymBreakQGT.lemma_H_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:39.754478+00:00
-- url     : https://prove2.me/theorems/cd43e1bd-b5bb-5576-b677-7c298bdb7b97
-- title:
--   Lemma H.5 — ∃Y: YC₁ = C₂, H₂ ≥ YH₁Y† ⇔ C₁†H₁⁻¹C₁ ≥ C₂†H₂⁻¹C₂
-- statement:
--   **Lemma H.5** (arXiv:2609.11926v3, SM p. 37). Let `H_i > 0` be `m_i × m_i` Hermitian and
--   `C_i ∈ ℂ^{m_i×p}`, `i = 1, 2`. Then: there is `Y ∈ ℂ^{m₂×m₁}` with `Y C₁ = C₂` and `H₂ ≥ Y H₁ Y†`
--   iff `C₁† H₁⁻¹ C₁ ≥ C₂† H₂⁻¹ C₂`.
--
--   Differences from the source:
--   - encoding: m_i × m_i and m_i × p matrices → matrices indexed by finite types; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma H.5, SM p. 37 (PDF 47)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma H.5** (arXiv:2609.11926v3, SM p. 37). Let `H_i > 0` be `m_i × m_i` Hermitian and
`C_i ∈ ℂ^{m_i×p}`, `i = 1, 2`. Then: there is `Y ∈ ℂ^{m₂×m₁}` with `Y C₁ = C₂` and `H₂ ≥ Y H₁ Y†`
iff `C₁† H₁⁻¹ C₁ ≥ C₂† H₂⁻¹ C₂`. -/
theorem lemma_H_5 {m₁ m₂ p : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    [Fintype p] (H₁ : Matrix m₁ m₁ ℂ) (H₂ : Matrix m₂ m₂ ℂ) (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    (C₁ : Matrix m₁ p ℂ) (C₂ : Matrix m₂ p ℂ) :
    (∃ Y : Matrix m₂ m₁ ℂ, Y * C₁ = C₂ ∧ (H₂ - Y * H₁ * Yᴴ).PosSemidef) ↔
      (C₁ᴴ * H₁⁻¹ * C₁ - C₂ᴴ * H₂⁻¹ * C₂).PosSemidef := by sorry

end SymBreakQGT
