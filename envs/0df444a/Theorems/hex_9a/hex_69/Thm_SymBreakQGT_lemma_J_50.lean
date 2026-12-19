-- Prove2me | Theorems.hex_9a.hex_69.Thm_SymBreakQGT_lemma_J_50
-- name    : SymBreakQGT.lemma_J_50
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:22.856625+00:00
-- url     : https://prove2.me/theorems/9a690e04-6989-5d51-8b06-f8419f9b626f
-- title:
--   Lemma J.50 — local splitting e^A e^B = e^M h in U(H) with ‖M − (A+B)‖ ≤ C_H(‖A‖+‖B‖)²
-- statement:
--   **Lemma J.50** (local splitting of products in `U(H)`; arXiv:2609.11926v3, SM p. 102). There are
--   structural constants `s₀, C_H > 0` such that for all `A, B ∈ u_hor` with `‖A‖ + ‖B‖ ≤ s₀` there exist
--   `M ∈ u_hor` and `h ∈ H` (the stabilizer `Π_a U(V_a)`: unitaries commuting with `ρ₀`) with
--   `e^A e^B = e^M h` and `‖M − (A + B)‖ ≤ C_H (‖A‖ + ‖B‖)²` (J.389). `u_hor` is the set of anti-Hermitian
--   `G` with `𝒟(G) = 0` (I.4); norms are operator norms.
--
--   Differences from the source:
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: a structural constant (independent of n, λ, Z) / for all sufficiently large n → ∃ C before ∀ᶠ n and before every ∀ over λ, Z, X; reason: quantifier order of a structural constant
--   - encoding: u_hor and the stabilizer H = Π_a U(V_a) → anti-Hermitian matrices with zero pinching; unitaries commuting with ρ₀; reason: V_a are the eigenspaces of ρ₀ including its kernel
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma J.50, SM p. 92 (PDF 102)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma J.50** (local splitting of products in `U(H)`; arXiv:2609.11926v3, SM p. 102). There are
structural constants `s₀, C_H > 0` such that for all `A, B ∈ u_hor` with `‖A‖ + ‖B‖ ≤ s₀` there exist
`M ∈ u_hor` and `h ∈ H` (the stabilizer `Π_a U(V_a)`: unitaries commuting with `ρ₀`) with
`e^A e^B = e^M h` and `‖M − (A + B)‖ ≤ C_H (‖A‖ + ‖B‖)²` (J.389). `u_hor` is the set of anti-Hermitian
`G` with `𝒟(G) = 0` (I.4); norms are operator norms. -/
theorem lemma_J_50 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e) :
    ∃ s₀ CH : ℝ, 0 < s₀ ∧ 0 < CH ∧ ∀ A B : Matrix d d ℂ,
      Aᴴ = -A → pinch μ e A = 0 → Bᴴ = -B → pinch μ e B = 0 → opNorm A + opNorm B ≤ s₀ →
      ∃ (Mh h : Matrix d d ℂ), Mhᴴ = -Mh ∧ pinch μ e Mh = 0 ∧
        h ∈ Matrix.unitaryGroup d ℂ ∧ h * ρ₀ = ρ₀ * h ∧
        NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp Mh * h ∧
        opNorm (Mh - (A + B)) ≤ CH * (opNorm A + opNorm B) ^ 2 := by sorry

end SymBreakQGT
