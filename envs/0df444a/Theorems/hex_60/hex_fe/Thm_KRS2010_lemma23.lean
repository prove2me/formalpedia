-- Prove2me | Theorems.hex_60.hex_fe.Thm_KRS2010_lemma23
-- name    : KRS2010.lemma23
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:32:50.261936+00:00
-- url     : https://prove2.me/theorems/60fe9c1e-c361-55ba-920a-0b984cabcba1
-- title:
--   Lemma 2.3: descending ladder Bernstein exponent and Lévy density
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths, Laplace exponent $\psi$ and Gaussian coefficient $\sigma$. Let $\pi$ be a density of its negative jump magnitudes. Let $q\ge0$ and $b=\Phi(q)$ be the largest nonnegative root of $\psi(b)=q$. There exist a nonnegative killing rate $\eta$ and a continuous Bernstein exponent $k$ on $[0,\infty)$ with drift $\sigma^2/2$ and positive-jump Lévy density $p_q(x)=\int_0^\infty e^{-bs}\pi(x+s)\,ds$, satisfying $(\theta-b)k(\theta)=\psi(\theta)-q$ for every $\theta\ge0$. The killing rate is $q/b$ for $b>0$ and the right-hand limit of $\psi(\theta)/\theta$ at zero for $b=0$. Also $\lim_{\theta\to\infty}k(\theta)/\theta=\sigma^2/2$, and for $x>0$ the tail of $p_q$ is finite and equals $e^{bx}\int_x^\infty e^{-by}T(y)\,dy$, where $T(y)=\int_y^\infty\pi(z)\,dz$. If $\pi$ is nonincreasing, then $p_q$ is nonincreasing. The exponent is the normalised descending ladder exponent specified by the Wiener–Hopf identity, including its continuous value at the removable singularity.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 553, 562–563, Lemma 2.3: descending ladder Bernstein exponent and Lévy density.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.lemma23
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 ≤ q)
    (π : ℝ → ℝ) (hπ : KRS2010.LevyDensity X.ν π)
    (b : ℝ) (hb : KRS2010.root X.ψ q b) :
    ∃ η : ℝ, ∃ k : ℝ → ℝ,
      Kyprianou.Ch05.IsKilledLaplaceTriplet η (X.σ^2/2)
        (volume.withDensity (fun x : ℝ =>
          if 0 < x then ENNReal.ofReal (KRS2010.ladderDensity π b x) else 0)) k ∧
      ContinuousOn k (Ici 0) ∧
      (∀ θ : ℝ, 0 ≤ θ → (θ-b)*k θ = X.ψ θ - q) ∧
      (0 < b → η = q/b) ∧
      (b = 0 → Tendsto (fun θ : ℝ => X.ψ θ / θ) (𝓝[>] 0) (𝓝 η)) ∧
      (Tendsto (fun θ : ℝ => k θ / θ) atTop (𝓝 (X.σ^2/2))) ∧
      (∀ x > (0 : ℝ), IntegrableOn (KRS2010.ladderDensity π b) (Ioi x) ∧
        KRS2010.tail (KRS2010.ladderDensity π b) x =
          Real.exp (b*x) * ∫ y in Ioi x, Real.exp (-b*y) * KRS2010.tail π y) ∧
      (AntitoneOn π (Ioi 0) → AntitoneOn (KRS2010.ladderDensity π b) (Ioi 0)) := by sorry
