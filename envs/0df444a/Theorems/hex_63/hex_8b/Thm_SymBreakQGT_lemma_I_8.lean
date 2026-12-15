-- Prove2me | Theorems.hex_63.hex_8b.Thm_SymBreakQGT_lemma_I_8
-- name    : SymBreakQGT.lemma_I_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:51.718835+00:00
-- url     : https://prove2.me/theorems/638b392f-90ac-5e47-ba58-95adde1b702f
-- title:
--   Lemma I.8 — p_{λ,n} > 0 iff λ_{R+1} = 0
-- statement:
--   **Lemma I.8** (arXiv:2609.11926v3, SM p. 50). For the eigenvalues `μ₁ ≥ ⋯ ≥ μ_d ≥ 0` of `ρ₀`
--   (rank `R`) and `λ ⊢ n` with at most `d` rows, `p_{λ,n} > 0` iff `λ_{R+1} = 0`.
--
--   Differences from the source:
--   - encoding: partitions λ ⊢ n with ℓ(λ) ≤ d, s_λ, dim K_λ → published OneHalfDeFinetti.Par, schur (sum over semistandard tableaux), dimV (number of standard tableaux); reason: combinatorial formulas for the Schur polynomial and dim K_λ
--   - reading: p_{λ,n} = Z_λ dim K_λ with Z_λ = Tr π_λ(ρ₀) (Schur–Weyl blocks, Fact I.7) → pLam μ λ = dim K_λ · s_λ(μ); reason: Tr π_λ(ρ₀) = s_λ(μ) (Weyl character formula); Fact I.7 is quoted
--   - encoding: μ₁ ≥ ⋯ ≥ μ_d the eigenvalues of ρ₀ (I.32), λ_{R+1} = 0 → antitone μ, RowsBeyondRankVanish (rows of index ≥ R vanish); reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma I.8, SM p. 50 (PDF 60)

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma I.8** (arXiv:2609.11926v3, SM p. 50). For the eigenvalues `μ₁ ≥ ⋯ ≥ μ_d ≥ 0` of `ρ₀`
(rank `R`) and `λ ⊢ n` with at most `d` rows, `p_{λ,n} > 0` iff `λ_{R+1} = 0`. -/
theorem lemma_I_8 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (n : ℕ) (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D) :
    0 < pLam μ lam ↔ RowsBeyondRankVanish μ lam := by sorry

end SymBreakQGT
