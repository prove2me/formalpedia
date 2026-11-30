-- Prove2me | Theorems.hex_c4.hex_b4.Thm_KRS2010_lemma43
-- name    : KRS2010.lemma43
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:33:43.541132+00:00
-- url     : https://prove2.me/theorems/c4b4072a-b009-54c6-95d3-1b59bdfeefe7
-- title:
--   Lemma 4.3: nonpositive discounted generator of the candidate
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume $\pi$ is log-convex, $X$ has unbounded variation with no Gaussian component, and $a^*>0$. For every $x>0$, the compensated jump integral of the candidate $v_{a^*}$ is integrable and $(\Gamma-q)v_{a^*}(x)\le0$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 559–560, Lemma 4.3: nonpositive discounted generator of the candidate.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.lemma43
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W) :
    ∀ x > (0 : ℝ), X.GeneratorIntegrable (barrierValue W (KRS2010.aStar W)) x ∧
      X.generator (barrierValue W (KRS2010.aStar W)) x -
        q * barrierValue W (KRS2010.aStar W) x ≤ 0 := by sorry
