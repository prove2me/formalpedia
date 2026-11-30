-- Prove2me | Theorems.hex_a2.hex_3f.Thm_KRS2010_theorem13
-- name    : KRS2010.theorem13
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:31:53.629133+00:00
-- url     : https://prove2.me/theorems/a23f9a04-bac5-52e5-a3b1-d32779a58ed6
-- title:
--   Theorem 1.3: ultimate strict convexity and Gaussian smoothness
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. If $\pi$ is log-convex on $(0,\infty)$, then $a^*$ is the greatest element of $S$, $W\in C^1(0,\infty)$ and both $W$ and $W'$ are strictly convex on $(a^*,\infty)$. If $\sigma>0$, then $W\in C^2(0,\infty)$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 551, Theorem 1.3: ultimate strict convexity and Gaussian smoothness.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.theorem13
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π) :
    IsGreatest (KRS2010.minimisers W) (KRS2010.aStar W) ∧
      ContDiffOn ℝ 1 W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) W ∧
      StrictConvexOn ℝ (Ioi (KRS2010.aStar W)) (deriv W) ∧
      (0 < X.σ → ContDiffOn ℝ 2 W (Ioi 0)) := by sorry
