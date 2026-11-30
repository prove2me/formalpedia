-- Prove2me | Theorems.hex_d0.hex_49.Thm_KRS2010_lemma42
-- name    : KRS2010.lemma42
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T22:33:30.917683+00:00
-- url     : https://prove2.me/theorems/d0497a87-1697-5c91-b1f2-0e43b8adbbfc
-- title:
--   Lemma 4.2: harmonicity below a positive barrier
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. For $q>0$ write $W=W^{(q)}$ for the $q$-scale function. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Set $S=\{a\ge0:d(a)\le d(x)\text{ for every }x\ge0\}$ and $a^*=\sup S$ in the reals. Assume $\pi$ is log-convex, $X$ has unbounded variation with no Gaussian component, and $a^*>0$. For every $a>0$ and every $0<x<a$, the compensated jump integral for $v_a$ is integrable and $(\Gamma-q)v_a(x)=0$.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 558–559, Lemma 4.2: harmonicity below a positive barrier.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.lemma42
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (hlc : KRS2010.LogConvexPositive π)
    (hBV : ¬ X.BoundedVariation) (hσ : X.σ = 0)
    (ha : 0 < KRS2010.aStar W) :
    ∀ a x : ℝ, 0 < x → x < a →
      X.GeneratorIntegrable (barrierValue W a) x ∧
      X.generator (barrierValue W a) x - q * barrierValue W a x = 0 := by sorry
