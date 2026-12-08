-- Prove2me | Theorems.hex_7d.hex_74.Thm_LoeffenRenaud2010_lemma52
-- name    : LoeffenRenaud2010.lemma52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:18.705328+00:00
-- url     : https://prove2.me/theorems/7d74c104-3da9-5130-9afa-b2701208ba8a
-- title:
--   Lemma 5.2: harmonicity of scale function and affine-penalty base
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. Write $H(x)=S+\int_0^x A(y)\,dy$ for $x\ge0$ and $H(x)=S+Kx$ for $x<0$. The candidate barrier value at level $b$ is $H(x)+F(b)W(x)$ on $0\le x\le b$, extended by $x-b+H(b)+F(b)W(b)$ above $b$ and by $S+Kx$ below zero. Suppose $W'$ is locally absolutely continuous with an essentially bounded density on every compact positive interval, equivalently locally Lipschitz. Then for every $x>0$, both compensated generator integrals are absolutely integrable, and $(\Gamma-q)W(x)=0$ and $(\Gamma-q)H(x)=0$.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 18, 24.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma52
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hac : LoeffenRenaud2010.LocallyLipschitzDerivative W) :
    ∀ x > (0 : ℝ), X.GeneratorIntegrable W x ∧
      X.generator W x - q*W x = 0 ∧
      X.GeneratorIntegrable (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x ∧
      X.generator (LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x - q*(LoeffenRenaud2010.base W q (LoeffenRenaud2010.meanRate X) S K) x = 0 := by sorry
