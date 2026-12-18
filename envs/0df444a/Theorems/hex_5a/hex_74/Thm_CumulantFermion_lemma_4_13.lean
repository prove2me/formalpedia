-- Prove2me | Theorems.hex_5a.hex_74.Thm_CumulantFermion_lemma_4_13
-- name    : CumulantFermion.lemma_4_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:15.144273+00:00
-- url     : https://prove2.me/theorems/5a74ed94-e652-5820-9e72-878f93790ebe
-- title:
--   Lemma 4.13 (corrected: $f_{<0}$ for $\tau\in[-\beta,0]$, $f_{\ge0}$ for $\tau\in[0,\beta]$) — degree-$n$ approximations with error $2\rho^{-n}/(\rho-1)$
-- statement:
--   For a finite mode set $\Omega$, Hermitian $h$ with spectral norm $\|h\|>0$, $\beta>0$ and every $n$: for every $\tau\in[-\beta,0]$ there is a real polynomial $f_{n,<0}$ of degree at most $n$ with $\sup_{x\in[-\|h\|,\|h\|]}|f_{<0}(x)-f_{n,<0}(x)|\le2\rho^{-n}/(\rho-1)$, and for every $\tau\in[0,\beta]$ there is $f_{n,\ge0}$ with $\sup_{x\in[-\|h\|,\|h\|]}|f_{\ge0}(x)-f_{n,\ge0}(x)|\le2\rho^{-n}/(\rho-1)$; $\rho=\pi/(2\beta\|h\|)+\sqrt{1+\pi^2/(4\beta^2\|h\|^2)}$, $f_{<0}(x)=e^{-\tau x}(1+e^{\beta x})^{-1}$, $f_{\ge0}(x)=e^{-\tau x}(1+e^{-\beta x})^{-1}$.
--
--   Differences from the source:
--   - correction: f_{<0}, f_{≥0} with τ unrestricted (the proof says τ ∈ [−β, β]) → f_{<0} for τ ∈ [−β, 0] and f_{≥0} for τ ∈ [0, β]; reason: g_τ = −1_{τ<0} f_{<0}(h) + 1_{τ≥0} f_{≥0}(h) (p. 52) uses f_{<0} only for τ < 0 and f_{≥0} only for τ ≥ 0; the proof's bound |f̃_{<0}(z)| ≤ 1 fails for τ > 0 (τ = β, large β‖h‖: f_{<0}(−‖h‖) ≈ e^{β‖h‖} exceeds 2ρ^0/(ρ−1) ≈ 4β‖h‖/π at n = 0)
--   - reading: degree n polynomials → real polynomials of degree at most n; reason: the Chebyshev truncation Σ_{k≤n} a_k T_k has degree ≤ n
--   - encoding: β, ‖h‖ (unstated) → β > 0, ‖h‖ > 0, ‖h‖ the spectral norm ‖toEuclideanCLM h‖; reason: ρ is undefined otherwise
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.13, p. 53

import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.13**, with `f_{<0}` for `τ ∈ [−β, 0]` and `f_{≥0}` for `τ ∈ [0, β]`. For Hermitian `h`
with `‖h‖ > 0` (spectral norm), `β > 0` and every `n`, there are real polynomials `f_{n,<0}`, `f_{n,≥0}` of
degree at most `n` with `sup_{x ∈ [−‖h‖, ‖h‖]} |f_{<0}(x) − f_{n,<0}(x)| ≤ 2ρ^{−n}/(ρ−1)` and
`sup_{x ∈ [−‖h‖, ‖h‖]} |f_{≥0}(x) − f_{n,≥0}(x)| ≤ 2ρ^{−n}/(ρ−1)`, `ρ = π/(2β‖h‖) + √(1 + π²/(4β²‖h‖²))`
(arXiv:2512.12010v2, Lemma 4.13, p. 53; p. 52). -/
theorem lemma_4_13 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 < β) (hpos : 0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖) (n : ℕ) :
    (∀ τ ∈ Set.Icc (-β) 0, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖) ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖,
        |fNeg β τ x - p.eval x| ≤
          2 * (chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ^ n)⁻¹ /
            (chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ - 1)) ∧
    (∀ τ ∈ Set.Icc 0 β, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      ∀ x ∈ Set.Icc (-‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖) ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖,
        |fNonneg β τ x - p.eval x| ≤
          2 * (chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ^ n)⁻¹ /
            (chebRho β ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ - 1)) := by sorry

end CumulantFermion
