-- Prove2me | Theorems.hex_83.hex_12.Thm_CatalyticLorenzRE_lemma_16
-- name    : CatalyticLorenzRE.lemma_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:16.808311+00:00
-- url     : https://prove2.me/theorems/83123bf7-7036-5769-bd0f-b1b0cc771383
-- title:
--   Lemma 16 — constancy of 𝔾 on joint (J, K) level sets ⇒ 𝔾 = g ∘ J with g continuous nondecreasing
-- statement:
--   **Lemma 16.** Let $\mathbb G$ be real-valued on admissible curves, pointwise monotone and uniformly continuous on each fixed upper-threshold sector. Suppose $J[h_0]=J[h_1]$ and $K[h_0]=K[h_1]$ imply $\mathbb G[h_0]=\mathbb G[h_1]$ for all admissible $h_0,h_1$ with $h_0(\gamma)=h_1(\gamma)=1-\gamma$ on $[0,\delta]$ for some $\delta\in(0,1)$. Then there is a continuous nondecreasing $g:[0,\infty)\to\mathbb R$ with $\mathbb G[h]=g(J[h])$ for every admissible curve $h$.
--
--   Differences from the source:
--   - encoding: 𝔾 defined on admissible curves h : [0,∞) → [0,1] → `G : (ℝ → ℝ) → ℝ`, its properties stated only for admissible inputs (`IsRegularCurveFun`); reason: only values on admissible curves enter; two admissible functions equal on [0,∞) have equal 𝔾 by pointwise monotonicity
--   - encoding: g : [0, ∞) → ℝ continuous nondecreasing → g : ℝ → ℝ with `ContinuousOn g (Ici 0)` and `MonotoneOn g (Ici 0)`; reason: D ⩾ 0 on every pair, so only g on [0,∞) enters; every g on [0,∞) extends to ℝ
--   - encoding: J, K as integrals over (0,∞) (D.2) → Lebesgue integrals over Ioi 0 with the factor 1/ln 2; reason: J is finite on admissible curves and K on curves equal to 1 − γ near 0, the only place K enters
-- source:
--   Gour, A Single Physical Principle Determines Quantum Relative Entropy, arXiv:2607.01712v4, Lemma 16, p. 19

import Mathlib
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

open Matrix MeasureTheory
open scoped ComplexOrder

namespace CatalyticLorenzRE

/-- **Lemma 16** (Reduction to two fixed entropy values; arXiv:2607.01712v4, Lemma 16 and (D.4),
p. 19). Let `𝔾` be pointwise monotone and uniformly continuous on each fixed upper-threshold
sector of admissible curves. Suppose `J[h₀] = J[h₁]` and `K[h₀] = K[h₁]` imply `𝔾[h₀] = 𝔾[h₁]` for
all admissible curves with `h₀(γ) = h₁(γ) = 1 - γ` on `[0, δ]` for some `δ ∈ (0, 1)`. Then there is
a continuous nondecreasing `g : [0, ∞) → ℝ` with `𝔾[h] = g(J[h])` for every admissible `h`. -/
theorem lemma_16 (G : (ℝ → ℝ) → ℝ) (hG : IsRegularCurveFun G)
    (hJK : ∀ h₀ h₁ : ℝ → ℝ, IsAdmissible h₀ → IsAdmissible h₁ →
      (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ γ ∈ Set.Icc (0 : ℝ) δ, h₀ γ = 1 - γ ∧ h₁ γ = 1 - γ) →
      Jfun h₀ = Jfun h₁ → Kfun h₀ = Kfun h₁ → G h₀ = G h₁) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ici 0) ∧ MonotoneOn g (Set.Ici 0) ∧
      ∀ h : ℝ → ℝ, IsAdmissible h → G h = g (Jfun h) := by sorry

end CatalyticLorenzRE
