-- Prove2me | Theorems.hex_56.hex_eb.Thm_LoeffenRenaud2010_lemma32
-- name    : LoeffenRenaud2010.lemma32
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:09:18.496116+00:00
-- url     : https://prove2.me/theorems/56ebe75e-4bc4-5a31-8c8e-af8565dae133
-- title:
--   Lemma 3.2: affine-penalty barrier valuation
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero, with nonmonotone paths, Gaussian coefficient $\sigma$, signed Lévy measure $\nu$ on $(-\infty,0)$ and Laplace exponent $\psi$. Assume its filtration is right-continuous and complete at time zero. Fix $q>0$ and a $q$-scale function $W=W^{(q)}$. Assume $W\in C^1(0,\infty)$. Suppose $\int_{(-\infty,-1]}(-y)\nu(dy)<\infty$ and put $m=\psi'(0+)=\gamma+\int_{(-\infty,-1]}y\,\nu(dy)$, where $\gamma$ is the drift parameter for the cutoff $|y|<1$. Let $S\in\mathbb R$ and $0<K\le1$. For ordinary admissible strategies, the dividend process is adapted, nondecreasing, left-continuous and initially zero. Right-jump payments cannot exceed reserves before ruin or at time zero; no dividend is paid at a strictly positive ruin time. Ruin is the first time the controlled surplus is strictly negative, interpreted as an infimum. The terminal reserve is the post-payment reserve at finite ruin. The value is expected discounted dividends on $[0,\tau)\cup\{0\}$ plus the discounted terminal payoff $S+KU_\tau$, zero terminal payoff at infinite ruin, in the extended reals. A separate immediate liquidation action pays $x+S$ at initial reserve $x\ge0$. The optimal value is the supremum over ordinary admissible strategies and this action. Define $\overline W(x)=\int_0^x W(y)\,dy$, $A(x)=K(1-mW(x)+q\overline W(x))+SqW(x)$, $F(x)=(1-A(x))/d(x)$ with $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Division by $+\infty$ is zero. Let $B=\{b\ge0:F(b)\ge F(x)\text{ for every }x\ge0\}$ and $b^*=\sup B$ in the reals. Write $H(x)=S+\int_0^x A(y)\,dy$ for $x\ge0$ and $H(x)=S+Kx$ for $x<0$. The candidate barrier value at level $b$ is $H(x)+F(b)W(x)$ on $0\le x\le b$, extended by $x-b+H(b)+F(b)W(b)$ above $b$ and by $S+Kx$ below zero. For every $b\ge0$ and $x\ge0$, the barrier strategy is admissible and its value equals the stated candidate barrier value.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 15.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma32
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1) :
    ∀ b x : ℝ, 0 ≤ b → 0 ≤ x →
      LoeffenRenaud2010.admissible X x (barrierStrategy X x b) ∧
      LoeffenRenaud2010.strategyValue X q x S K (barrierStrategy X x b) =
        (LoeffenRenaud2010.barrierValue W q (LoeffenRenaud2010.meanRate X) S K b x : EReal) := by sorry
