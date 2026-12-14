-- Prove2me | Theorems.hex_a1.hex_b4.Thm_SymBreakQGT_lemma_I_10
-- name    : SymBreakQGT.lemma_I_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:53.66221+00:00
-- url     : https://prove2.me/theorems/a1b4750d-462a-5b11-b0bd-61b766c78c1d
-- title:
--   Lemma I.10 — Schur polynomial bound s_λ(μ₁,…,μ_R) ≤ (n+1)^{R(R−1)/2} Π μ_i^{λ_i}
-- statement:
--   **Lemma I.10** (Schur polynomial bound; arXiv:2609.11926v3, SM p. 51). For any `λ ⊢ n` with
--   `λ_{R+1} = 0`, `s_λ(μ₁, …, μ_R) ≤ (n + 1)^{R(R−1)/2} Π_{i=1}^R μ_i^{λ_i}` (I.68). (The rows beyond `R`
--   are empty and `μ_i = 0` there, so `s_λ(μ₁, …, μ_d) = s_λ(μ₁, …, μ_R)`.)
--
--   Differences from the source:
--   - encoding: partitions λ ⊢ n with ℓ(λ) ≤ d, s_λ, dim K_λ → published OneHalfDeFinetti.Par, schur (sum over semistandard tableaux), dimV (number of standard tableaux); reason: combinatorial formulas for the Schur polynomial and dim K_λ
--   - encoding: s_λ(μ₁, …, μ_R) → schur D λ μ in all d variables; reason: μ_i = 0 for i > R and λ_{R+1} = 0, so the extra variables contribute nothing
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma I.10, SM p. 51 (PDF 61)

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma I.10** (Schur polynomial bound; arXiv:2609.11926v3, SM p. 51). For any `λ ⊢ n` with
`λ_{R+1} = 0`, `s_λ(μ₁, …, μ_R) ≤ (n + 1)^{R(R−1)/2} Π_{i=1}^R μ_i^{λ_i}` (I.68). (The rows beyond `R`
are empty and `μ_i = 0` there, so `s_λ(μ₁, …, μ_d) = s_λ(μ₁, …, μ_R)`.) -/
theorem lemma_I_10 {D : ℕ} (μ : Fin D → ℝ) (hμ : Antitone μ) (hμ0 : ∀ i, 0 ≤ μ i) (hμ1 : ∑ i, μ i = 1) (n : ℕ) (lam : Fin D → ℕ) (hlam : lam ∈ OneHalfDeFinetti.Par n D)
    (hR : RowsBeyondRankVanish μ lam) :
    OneHalfDeFinetti.schur D lam μ ≤ ((n : ℝ) + 1) ^ (rankOf μ * (rankOf μ - 1) / 2) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin D => (i : ℕ) < rankOf μ), μ i ^ lam i := by sorry

end SymBreakQGT
