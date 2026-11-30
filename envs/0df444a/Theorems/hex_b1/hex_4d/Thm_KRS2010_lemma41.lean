-- Prove2me | Theorems.hex_b1.hex_4d.Thm_KRS2010_lemma41
-- name    : KRS2010.lemma41
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:33:18.639734+00:00
-- url     : https://prove2.me/theorems/b14d2607-bb9e-51ec-9f33-dc5d282d5a82
-- title:
--   Lemma 4.1: generator domain and continuity of barrier values
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume $\pi$ is log-convex, $X$ has unbounded variation with no Gaussian component, and $a^*>0$. For every $a>0$, the barrier-value function $v_a$ is continuously differentiable on $(0,\infty)$, its compensated jump integral is absolutely integrable at each $x>0$, and its generator $\Gamma v_a$ is continuous on $(0,a)$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 557–558, Lemma 4.1: generator domain and continuity of barrier values.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.lemma41
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W) :
    ∀ a : ℝ, 0 < a →
      ContDiffOn ℝ 1 (barrierValue W a) (Ioi 0) ∧
      (∀ x > (0 : ℝ), X.GeneratorIntegrable (barrierValue W a) x) ∧
      ContinuousOn (X.generator (barrierValue W a)) (Ioo 0 a) := by sorry
