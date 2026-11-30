-- Prove2me | Theorems.hex_d9.hex_20.Thm_RandomIsetThreshold_Degree_lemma_4_5_O
-- name    : RandomIsetThreshold.Degree.lemma_4_5_O
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:29.861997+00:00
-- url     : https://prove2.me/theorems/d920ccb8-eb94-5883-a17d-8f1064e12d69
-- title:
--   Lemma 4.5, inequality (45): overlap-gap event
-- statement:
--   Fix an integer $r\ge2$ and $\varepsilon\in(0,1]$. There are $d_0\ge e$, $\xi_0\in(0,1/2]$ and $n_1\ge4$ such that the following holds for all $d\ge d_0$, $\xi\in(0,\xi_0]$, $n\ge n_1$, all edge-probabilities $d/n^{r-1}\le p\le 1-n^{-\xi}$, every $\kappa\in(0,1/e)$ with resampling rate $\tau=\log(1/\kappa)/(pL^r)\le1/2$, and every random function $f$ with seed law $\mu$.
--
--   Let $G_0,\dots,G_T$ be the resampling path of Section 4.1 with horizon $T=mK$, $K=\lceil192/\varepsilon^2\rceil$, let $L$ be the scale (1) and $\ell=\log(n^{r-1}p)$. Let $\mathcal O$ be the overlap-gap event: there is no sequence $(S_0,\dots,S_K)$ of vertex sets with $|S_i|\ge(1+\varepsilon)L$ for all $i$, with
--
--   $$\Bigl|S_i\setminus\bigcup_{0\le j<i}S_j\Bigr|\in\bigl[\varepsilon L/4,\ \varepsilon L/2\bigr]\quad(1\le i\le K),$$
--
--   and with times $0\le t_0<\dots<t_K\le T$ such that each $S_i$ is independent in $G_{t_i}$. Let $\mathcal M$ be the maximum-size event of (44). Then
--
--   $$\mathbb P(\neg\mathcal O\cap\mathcal M)\le T^{4K}e^{-\ell L}.$$
--
--   This is the ensemble multi-overlap-gap estimate of Lemma 4.5.
--
--   **Formalization Note** The statement is the second conjunct of the platform statement `lemma_4_5`, with the same quantifier order and definitions from `ResamplingPath`.
-- source:
--   Cho–Warnke, Algorithmic thresholds for finding large independent sets in random graphs, STOC 2027 submission #260, Lemma 4.5, inequality (45), p. 16; proof in Section 4.5.2, pp. 18–19

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath

open MeasureTheory
open scoped ENNReal BigOperators
universe u_lemma_4_5_O

namespace RandomIsetThreshold.Degree

theorem lemma_4_5_O
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5_O) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ ((eventO p ε κ)ᶜ ∩ eventM p ε κ) ≤
        (T : ℝ) ^ (4 * K) * Real.exp (-ell * L) := by sorry
end RandomIsetThreshold.Degree
