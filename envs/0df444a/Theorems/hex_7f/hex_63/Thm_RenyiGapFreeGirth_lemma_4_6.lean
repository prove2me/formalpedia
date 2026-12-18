-- Prove2me | Theorems.hex_7f.hex_63.Thm_RenyiGapFreeGirth_lemma_4_6
-- name    : RenyiGapFreeGirth.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:09.796555+00:00
-- url     : https://prove2.me/theorems/7f634a7b-df62-5816-8b79-a4b260add7b3
-- title:
--   Lemma 4.6 (Smoothed majorization): $x_\delta\prec\lambda(\rho)$ and the bounds (73)-(75)
-- statement:
--   Let $\rho,\sigma\in M_b(\mathbb C)$ be states and $x=(x_1,\dots,x_b)$ a decreasing probability vector with $x_b=0$, $x_1\ge2/b$ and $x\prec\lambda(\sigma)$. Suppose $\frac12\|\rho-\sigma\|_1\le\delta<1/b$ and set $\varepsilon=b\delta$, $x_\delta=(1-\varepsilon)x+\frac\varepsilon b1_b$. Then $x_\delta\prec\lambda(\rho)$ (72); for $1<p<\infty$, $H_p(\rho)\le H_p(x)-\frac p{p-1}\log(1-\varepsilon)$ (73); $H_\infty(\rho)\le H_\infty(x)-\log(1-\varepsilon)$ (74); and $H_1(\rho)\le H_1(x)+\varepsilon\log b+h_b(\varepsilon)$ (75).
--
--   Differences from the source:
--   - encoding: x = (x_1, …, x_b) with entries x_1, x_b → b ≥ 1 (hypothesis 0 < b) and x : Fin b → ℝ with x_1 = x 0, x_b = x (b−1); reason: x_b is undefined for b = 0; the hypotheses x_1 ≥ 2/b, x_b = 0 already force b ≥ 2
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 4.6, p. 18

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 4.6 (Smoothed majorization)**, arXiv:2610.06533v1, pp. 18-19.
Let `ρ, σ ∈ M_b(ℂ)` be states and `x` a decreasing probability vector with `x_b = 0`,
`x₁ ≥ 2/b`, `x ≺ λ(σ)`. Suppose `(1/2)‖ρ − σ‖₁ ≤ δ < 1/b`; set `ε = bδ` and
`x_δ = (1 − ε)x + (ε/b)1_b`. Then `x_δ ≺ λ(ρ)` (72); for `1 < p < ∞`,
`H_p(ρ) ≤ H_p(x) − (p/(p − 1)) log(1 − ε)` (73); `H_∞(ρ) ≤ H_∞(x) − log(1 − ε)` (74); and
`H₁(ρ) ≤ H₁(x) + ε log b + h_b(ε)` (75). -/
theorem lemma_4_6 (b : ℕ) (hb0 : 0 < b) (ρ σ : Matrix (Fin b) (Fin b) ℂ)
    (hρ : IsState ρ) (hσ : IsState σ)
    (x : Fin b → ℝ) (hxanti : Antitone x) (hxnn : ∀ i, 0 ≤ x i) (hxsum : ∑ i, x i = 1)
    (hxb : x ⟨b - 1, by omega⟩ = 0) (hx1 : 2 / (b : ℝ) ≤ x ⟨0, hb0⟩)
    (hmaj : Majorized x (spec σ))
    (δ : ℝ) (hδ : traceNorm (ρ - σ) / 2 ≤ δ) (hδb : δ < 1 / (b : ℝ)) :
    let ε : ℝ := b * δ
    let xδ : Fin b → ℝ := fun i => (1 - ε) * x i + ε / b
    Majorized xδ (spec ρ) ∧
    (∀ p : ℝ, 1 < p →
        renyi (p : WithTop ℝ) ρ ≤ renyiVec (p : WithTop ℝ) x - p / (p - 1) * Real.log (1 - ε)) ∧
    renyi ⊤ ρ ≤ renyiVec ⊤ x - Real.log (1 - ε) ∧
    renyi ((1 : ℝ) : WithTop ℝ) ρ ≤
      renyiVec ((1 : ℝ) : WithTop ℝ) x + ε * Real.log b + hb ε := by sorry

end RenyiGapFreeGirth
