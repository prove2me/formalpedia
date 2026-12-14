-- Prove2me | Theorems.hex_68.hex_1c.Thm_SymBreakQGT_lemma_B_1
-- name    : SymBreakQGT.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:01.006485+00:00
-- url     : https://prove2.me/theorems/681cb60c-6bf5-5b03-a35f-f05906aed735
-- title:
--   Lemma B.1 — tail bound Tr(σ^{⊗n}(τ_{n,x}(C^{[n]}) − C^{[n]})²) ≤ κ_C n/x², κ_C ≤ 5(R+1)²‖C‖⁴
-- statement:
--   **Lemma B.1** (arXiv:2609.11926v3, SM p. 10). Let `η` satisfy (B.1) with constant `R`, `σ` a
--   state on a finite-dimensional space and `C` a Hermitian operator with `Tr(σC) = 0`. Then for every
--   positive integer `n` and `x > 0`,
--   `Tr(σ^{⊗n} (τ_{n,x}(C^{[n]}) − C^{[n]})²) ≤ (κ_C/x²) n` (B.8), with
--   `κ_C = (R + 1)² (3 (Tr σC²)² + |Tr σC⁴ − 3 (Tr σC²)²|)` (B.9), and `κ_C ≤ 5 (R + 1)² ‖C‖⁴` (B.10).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: Tr(σ^{⊗n}(τ(C^{[n]}) − C^{[n]})²) and Tr(σC^k) (real numbers) → their real parts; reason: the traces are real
--   - encoding: η of (B.1) → IsCutoff η R (smooth, compact support, η(t) = t on [−1,1], |η| ≤ R, R > 0); reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma B.1, SM p. 10 (PDF 20)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma B.1** (arXiv:2609.11926v3, SM p. 10). Let `η` satisfy (B.1) with constant `R`, `σ` a
state on a finite-dimensional space and `C` a Hermitian operator with `Tr(σC) = 0`. Then for every
positive integer `n` and `x > 0`,
`Tr(σ^{⊗n} (τ_{n,x}(C^{[n]}) − C^{[n]})²) ≤ (κ_C/x²) n` (B.8), with
`κ_C = (R + 1)² (3 (Tr σC²)² + |Tr σC⁴ − 3 (Tr σC²)²|)` (B.9), and `κ_C ≤ 5 (R + 1)² ‖C‖⁴` (B.10). -/
theorem lemma_B_1 {d : Type} [Fintype d] [DecidableEq d] (η : ℝ → ℝ) (R : ℝ) (hη : IsCutoff η R)
    (σ C : Matrix d d ℂ) (hσ : IsState σ) (hC : C.IsHermitian) (hσC : (σ * C).trace = 0) :
    let κC : ℝ := (R + 1) ^ 2 * (3 * ((σ * C ^ 2).trace.re) ^ 2 +
      |(σ * C ^ 4).trace.re - 3 * ((σ * C ^ 2).trace.re) ^ 2|)
    (∀ n : ℕ, 0 < n → ∀ x : ℝ, 0 < x →
      (ShadowTomography.UpperBound.tensorPow σ n * (hermFun (tauCut η n x) (siteSum C n) - siteSum C n) ^ 2).trace.re ≤
        κC / x ^ 2 * n) ∧
    κC ≤ 5 * (R + 1) ^ 2 * opNorm C ^ 4 := by sorry

end SymBreakQGT
