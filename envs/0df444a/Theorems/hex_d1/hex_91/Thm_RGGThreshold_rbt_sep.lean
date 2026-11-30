-- Prove2me | Theorems.hex_d1.hex_91.Thm_RGGThreshold_rbt_sep
-- name    : RGGThreshold.rbt_sep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:31.203141+00:00
-- url     : https://prove2.me/theorems/d1910f42-bb75-5b45-a637-13cdcad199d2
-- title:
--   Separating $e^{X-Y}$ (Lemma 8.1, upper bound)
-- statement:
--   Let $\mu$ be a probability measure on a measurable space $\Omega$, let $X,Y:\Omega\to\mathbb R$ be measurable, with $|X|\le B$, $0\le Y\le Y_{\max}$ pointwise, and let $K\ge \mathbb E\big[e^{2(X-\mathbb EX)}\big]$. Then
--
--   $$\mathbb E\big[e^{X-Y}\big]\;\le\;\mathbb E\big[e^{X}\big]\,\exp\Big(-\mathbb E[Y]+\sqrt K\,\sqrt{\operatorname{Var}(Y)}+Y_{\max}^2\Big).$$
--
--   This is the upper half of Lemma 8.1 of the source with explicit constants: the exponential moment of $X-Y$ factorises into that of $X$ and $e^{-\mathbb E Y}$, up to an error controlled by the fluctuations of $Y$. The source's term $\sqrt{\mathbb E[Y^4]}$ is replaced by the cruder bound $Y_{\max}^2$, which suffices when $Y$ is bounded.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 8.1, p.27

import Mathlib

open MeasureTheory

namespace RGGThreshold

theorem rbt_sep {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (B Ymax K : ℝ)
    (hXb : ∀ ω, |X ω| ≤ B) (hY0 : ∀ ω, 0 ≤ Y ω) (hYb : ∀ ω, Y ω ≤ Ymax)
    (hK : ∫ ω, Real.exp (2 * (X ω - ∫ ω', X ω' ∂μ)) ∂μ ≤ K) :
    ∫ ω, Real.exp (X ω - Y ω) ∂μ ≤
      (∫ ω, Real.exp (X ω) ∂μ) * Real.exp (-(∫ ω, Y ω ∂μ) +
        Real.sqrt K * Real.sqrt (∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ) + Ymax ^ 2) := by sorry

end RGGThreshold
