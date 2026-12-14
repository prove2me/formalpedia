-- Prove2me | Theorems.hex_d8.hex_ba.Thm_SymBreakQGT_lemma_I_13
-- name    : SymBreakQGT.lemma_I_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:53.433293+00:00
-- url     : https://prove2.me/theorems/d8ba7acc-adff-5343-b828-c3ebce5fa67e
-- title:
--   Lemma I.13 — typical block gaps: (δ_*/2)n ≤ s_ab(λ) ≤ 2n, s_ab/s_cd ≤ 4/δ_*, n/s_ab ≤ 2/δ_*
-- statement:
--   **Lemma I.13** (typical block gaps; arXiv:2609.11926v3, SM p. 53). Fix `α ∈ (1/2, 1)`.
--   Uniformly over `λ ∈ Λ_n` and for all sufficiently large `n`, `(δ_*/2) n ≤ s_ab(λ) ≤ 2n` (I.88) for every
--   pair `ζ_a > ζ_b`; in particular `s_ab(λ)/s_cd(λ) ≤ C = 4/δ_*` and `n/s_ab(λ) ≤ C' = 2/δ_*` for all
--   pairs `ζ_a > ζ_b`, `ζ_c > ζ_d` and all sufficiently large `n`. Blocks are given by representatives
--   `k ∈ I_a`, `l ∈ I_b`.
--
--   Differences from the source:
--   - encoding: partitions λ ⊢ n with ℓ(λ) ≤ d, s_λ, dim K_λ → published OneHalfDeFinetti.Par, schur (sum over semistandard tableaux), dimV (number of standard tableaux); reason: combinatorial formulas for the Schur polynomial and dim K_λ
--   - encoding: blocks a, b with ζ_a > ζ_b → representatives k ∈ I_a, l ∈ I_b with μ_k > μ_l; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma I.13, SM p. 53 (PDF 63)

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma I.13** (typical block gaps; arXiv:2609.11926v3, SM p. 53). Fix `α ∈ (1/2, 1)`.
Uniformly over `λ ∈ Λ_n` and for all sufficiently large `n`, `(δ_*/2) n ≤ s_ab(λ) ≤ 2n` (I.88) for every
pair `ζ_a > ζ_b`; in particular `s_ab(λ)/s_cd(λ) ≤ C = 4/δ_*` and `n/s_ab(λ) ≤ C' = 2/δ_*` for all
pairs `ζ_a > ζ_b`, `ζ_c > ζ_d` and all sufficiently large `n`. Blocks are given by representatives
`k ∈ I_a`, `l ∈ I_b`. -/
theorem lemma_I_13 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (α : ℝ) (hα : α ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ lam ∈ typicalSet μ α n, ∀ k l k' l' : Fin D, μ l < μ k →
      μ l' < μ k' →
      deltaStar μ / 2 * n ≤ blockGap μ lam k l ∧ blockGap μ lam k l ≤ 2 * n ∧
      blockGap μ lam k l / blockGap μ lam k' l' ≤ 4 / deltaStar μ ∧
      (n : ℝ) / blockGap μ lam k l ≤ 2 / deltaStar μ := by sorry

end SymBreakQGT
