-- Prove2me | Theorems.hex_4c.hex_37.Thm_KRS2010_theorem12
-- name    : KRS2010.theorem12
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:31:43.426166+00:00
-- url     : https://prove2.me/theorems/4c379560-2b56-58e8-b966-91fc2739276e
-- title:
--   Theorem 1.2: barrier optimality for log-convex Lévy densities
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume the filtration is right-continuous and complete at time zero. For an admissible strategy $D$, write $v_D(x)$ for expected discounted dividends paid on the closed interval from zero to ruin. No right-jump dividend may exceed the nonnegative available reserve at or before ruin. Let $v_*(x)$ be the supremum of these values. Suppose $\pi$ is log-convex on $(0,\infty)$. Then $a^*$ is the greatest element of $S$. For every $x\ge0$, the barrier strategy at $a^*$ is admissible, its dividend value equals the scale-function barrier value, and this equals $v_*(x)$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 551, Theorem 1.2: barrier optimality for log-convex Lévy densities.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.theorem12
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π) :
    IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧ (∀ x : ℝ, 0 ≤ x →
      KRS2010.admissible X x (barrierStrategy X x (KRS2010.aStar W)) ∧
      KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W)) =
        ENNReal.ofReal (barrierValue W (KRS2010.aStar W) x) ∧
      KRS2010.valueFunction X q x =
        KRS2010.dividendValue X q x (barrierStrategy X x (KRS2010.aStar W))) := by sorry
