-- Prove2me | Theorems.hex_98.hex_ea.Thm_RandomIsetThreshold_Degree_lemma_4_5_M
-- name    : RandomIsetThreshold.Degree.lemma_4_5_M
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:27.575265+00:00
-- url     : https://prove2.me/theorems/98ea8379-64d3-5af8-a1e2-e7fdff8ad3f1
-- title:
--   Lemma 4.5, inequality (44): maximum-size event
-- statement:
--   Fix an integer $r\ge2$ and $\varepsilon\in(0,1]$. There are $d_0\ge e$, $\xi_0\in(0,1/2]$ and $n_1\ge4$ such that the following holds for all $d\ge d_0$, $\xi\in(0,\xi_0]$, $n\ge n_1$, all edge-probabilities $d/n^{r-1}\le p\le 1-n^{-\xi}$, every $\kappa\in(0,1/e)$ with resampling rate $\tau=\log(1/\kappa)/(pL^r)\le1/2$, and every random function $f$ with seed law $\mu$.
--
--   Let $G_0,G_1,\dots$ be the resampling path of Section 4.1 (with $G_0\sim H_{n,p}$ and $G_{i+1}=G_i^{\tau}$), let $T=mK$ be the horizon with $m=\lceil\log(eb)/\tau\rceil$, $b=1/(1-p)$, $K=\lceil192/\varepsilon^2\rceil$, let $L$ be the scale (1) and $\ell=\log(n^{r-1}p)$. Let $\mathcal M$ be the event that no $G_i$ with $0\le i\le T$ contains an independent set of size at least $3L$. Then
--
--   $$\mathbb P(\neg\mathcal M)\le T^2e^{-\ell L}.$$
--
--   This is the first of the three exceptional-event estimates of Lemma 4.5; it lets the later union bounds restrict to independent sets of size below $3L$.
--
--   **Formalization Note** The statement is the first conjunct of the platform statement `lemma_4_5`, with the same quantifier order and definitions from `ResamplingPath`.
-- source:
--   Cho–Warnke, Algorithmic thresholds for finding large independent sets in random graphs, STOC 2027 submission #260, Lemma 4.5, inequality (44), p. 16; proof in Section 4.5.1, p. 18

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath

open MeasureTheory
open scoped ENNReal BigOperators
universe u_lemma_4_5_M

namespace RandomIsetThreshold.Degree

theorem lemma_4_5_M
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5_M) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ (eventM p ε κ)ᶜ ≤ (T : ℝ) ^ 2 * Real.exp (-ell * L) := by sorry
end RandomIsetThreshold.Degree
