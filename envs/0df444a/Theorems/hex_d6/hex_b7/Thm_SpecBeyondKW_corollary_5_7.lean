-- Prove2me | Theorems.hex_d6.hex_b7.Thm_SpecBeyondKW_corollary_5_7
-- name    : SpecBeyondKW.corollary_5_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:10.811218+00:00
-- url     : https://prove2.me/theorems/d6b7aa57-8534-5bc8-a2ad-a68950db882e
-- title:
--   Corollary 5.7 — simultaneous moment estimates for k ∈ [K]
-- statement:
--   Let $0<B<1$, $\rho\in\mathbb C^{d\times d}$ a mixed state and $\Pi$ a projector such that $\sigma=\Pi\rho\Pi$ has eigenvalues at most $B$. Using $n=O(d/B\varepsilon^2)$ copies of $\rho$ and a positive integer $K\le\sqrt n$, there exist estimators $\{\hat p_k\}_{k\in[K]}$ such that with high probability, for all $k\in[K]$ simultaneously,
--   $$|\hat p_k-\mathrm{tr}(\sigma^k)|\le2^{3K}K^{5K}\Big(\frac{B^{k/2}\varepsilon^k}{d^{k/2}}+B^k\varepsilon\Big).$$
--
--   Differences from the source:
--   - reading: "there exist estimators {p̂_k}" (the proof uses Definition 5.5’s estimators measured jointly, Remark 3.11) → the specific estimators of Definition 5.5 measured jointly on the same n copies (momentLaw with orders 1..K); reason: the proof’s witness; a statement about them implies the existential one
--   - encoding: "using n = O(d/Bε²) copies", "with high probability" → ∃ C₀ > 0, ∀ … n ≥ C₀ d/(Bε²), probability ≥ 0.99; reason: sufficiency reading of O(·) with an absolute constant; "high probability" is 0.99 (Section 3.1)
--   - encoding: ε ∈ (0,1), Section 5’s standing assumption (p. 36) → hypotheses 0 < ε < 1; reason: copied from the section preamble
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Corollary 5.7, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_ea.hex_97.Def_SpecBeyondKW_MomentEstimator

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Corollary 5.7**, arXiv:2607.27117v1, p. 42. There is an absolute constant `C₀ > 0` such that: let `0 < B < 1`,
`ε ∈ (0, 1)` (Section 5's standing assumption), `ρ ∈ ℂ^{d×d}` a mixed state and `Π` a projector such
that `σ = ΠρΠ` has eigenvalues at most `B`. Using `n ≥ C₀ d/(Bε²)` copies of `ρ` and a positive
integer `K ≤ √n`, the moment estimators `p̂_1, …, p̂_K` of Definition 5.5, measured jointly on the
same copies (Remark 3.11; law `momentLaw n (k ↦ k) ρ Π`), satisfy with probability at least `0.99`,
for all `k ∈ [K]` simultaneously,
`|p̂_k − tr(σᵏ)| ≤ 2^{3K} K^{5K} (B^{k/2} εᵏ / d^{k/2} + Bᵏ ε)`. -/
theorem corollary_5_7 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : ℕ) (B ε : ℝ) (ρ P : Matrix (Fin d) (Fin d) ℂ) (n K : ℕ),
      0 < B → B < 1 → 0 < ε → ε < 1 → QAlgorithms.IsDensityMatrix ρ → IsProjector P →
      (∀ i, spec (P * ρ * P) i ≤ B) → C₀ * d / (B * ε ^ 2) ≤ n → 1 ≤ K →
      (K : ℝ) ≤ Real.sqrt n →
      momentLaw n (fun i : Fin K => i.val + 1) ρ P {p | ∀ i : Fin K,
        |p i - rtr ((P * ρ * P) ^ (i.val + 1))| ≤
          2 ^ (3 * K) * (K : ℝ) ^ (5 * K) *
            (B ^ (((i.val + 1 : ℕ) : ℝ) / 2) * ε ^ (i.val + 1) / (d : ℝ) ^ (((i.val + 1 : ℕ) : ℝ) / 2) +
              B ^ (i.val + 1) * ε)} ≥ ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
