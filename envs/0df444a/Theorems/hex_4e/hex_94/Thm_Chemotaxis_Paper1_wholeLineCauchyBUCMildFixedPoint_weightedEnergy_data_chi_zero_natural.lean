-- Prove2me | Theorems.hex_4e.hex_94.Thm_Chemotaxis_Paper1_wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_natural
-- name    : Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_natural
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:25:28.32435+00:00
-- url     : https://prove2.me/theorems/4e94e328-41a7-57b7-9dea-a3873bf88f1a
-- title:
--   Conditional weighted energy inequality at zero chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be the real chemotactic flux, logistic reaction, and signal production exponents, respectively, and let the chemotactic sensitivity be $\chi=0$. Let $M\ge0$ be the truncation level, $T\ge0$ the terminal time, and $u_0$ a bounded uniformly continuous initial population on $\mathbb R$. Assume that the supremum norm contraction coefficient of the truncated mild map is less than one. At zero sensitivity this is $(1+L_R)T<1$, where $L_R$ is the logistic reaction Lipschitz coefficient used in that estimate. Let $u(s,x)$ be the resulting mild fixed point at time $s$ and spatial point $x$, extended constantly in time by its endpoint values outside $[0,T]$. This result is conditional on $0\le u(s,x)\le M$ for every $s\in[0,T]$ and $x\in\mathbb R$, and on the wave and data hypotheses below. Fix $0<t<T$ and a real weight exponent $\eta$ satisfying $0<\eta<1$ and $\eta<(1+|\chi|^{1/6})^{-1}$, which at $\chi=0$ is the same upper restriction.
--
--   Let $U,V$ be real population and signal profiles on $\mathbb R$ with speed $c>0$ strictly above the corrected required speed for the given parameters. Primes denote differentiation in the profile coordinate $y\in\mathbb R$. Require the traveling wave equations
--   $$
--   U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0
--   $$
--   and the limits $(U,V)\to(1,1)$ as $y\to-\infty$ and $(U,V)\to(0,0)$ as $y\to+\infty$. Require $0<U(y)\le\min\{1,e^{-\kappa(c)y}\}$ for every $y$, where $\kappa(c)$ is the exponential rate in the wave upper tail bound. The wave population bound at zero sensitivity is $1$, and require $1\le M$. The profile $U$ is continuous and differentiable, $U'$ is continuous and differentiable and tends to zero at both spatial infinities, and $V$ and $V'$ are differentiable with $0\le V(y)$, $|V(y)|\le1$, and $|V'(y)|\le1$ for all $y$.
--
--   Require real bounds $B_{\log},D,E,K,L,B$ with $B_{\log},D,L,B\ge0$ such that $|U'/U|\le B_{\log}$, $|U'|\le D$, and $|U''|\le E$ everywhere, with $U''$ continuous. The wave flux $F=U^mV'$ is differentiable everywhere with continuous derivative and satisfies $|F|\le K$ and $|F'|\le L$. The shifted logistic source $R=U+U(1-U^\alpha)$ is continuous and satisfies $|R|\le B$. For every $q>0$ and $x\in\mathbb R$, require $r\mapsto e^{-r}(\partial_xG_r*F)(x+cr)$ to be Lebesgue integrable on $[0,q]$, where $r$ is the heat evolution time, $G_r(x)=(4\pi r)^{-1/2}e^{-x^2/(4r)}$ for $r>0$ is the whole-line heat kernel, and $*$ denotes spatial convolution. Require $y\mapsto e^{2\eta y}|u_0(y)-U(y)|^2$ to be Lebesgue integrable on $\mathbb R$.
--
--   Define the full weighted population energy by $\mathcal E(s)=\int_{\mathbb R}e^{2\eta x}|u(s,x+cs)-U(x)|^2\,dx$, where $x$ in this integral is the coordinate in the frame moving at speed $c$ and $dx$ denotes spatial Lebesgue measure. Then
--
--   1. The scalar function $\mathcal E$ is differentiable at $t$.
--   2. Its time derivative satisfies
--   $$
--   \mathcal E'(t)\le 2(\eta^2-c\eta+1)\mathcal E(t).
--   $$
--
--   The result gives an instantaneous upper bound on the time derivative of the full weighted population energy relative to the traveling wave at zero sensitivity.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiZeroCoreConsequencesNatural.lean, lines 23-274, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_8a.hex_ff.Def_Chemotaxis_Paper1_Theorem12EnergyConstruction
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLineCauchyBUCMildFixedPoint_weightedEnergy_data_chi_zero_natural
    (p : CMParams) (hchi : p.χ = 0)
    {M T t Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (ht0 : 0 < t) (htT : t < T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta)
    (heta_one : eta < 1) (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {U V : ℝ → ℝ}
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv U y / U y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - U y| ^ 2)) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Traj s).1 x
    DifferentiableAt ℝ (weightedEnergy eta c u U) t ∧
      deriv (weightedEnergy eta c u U) t ≤
        2 * (eta ^ 2 - c * eta + 1) *
          weightedEnergy eta c u U t := by sorry
