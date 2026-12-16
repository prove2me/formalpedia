-- Prove2me | Theorems.hex_d0.hex_bf.Thm_Chemotaxis_Paper1_exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data
-- name    : Chemotaxis.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:37.510555+00:00
-- url     : https://prove2.me/theorems/d0bfe101-0feb-5ecd-ac94-957adbbedbba
-- title:
--   Conditional weighted population estimates in a traveling frame
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be the sensitivity, logistic reaction, and signal production exponents, respectively, and let $\chi\in\mathbb R$ be the chemotactic coefficient. Take real parameters $M,T,\ell,a,b$ with $M,T\ge0$, $0<\ell<a\le b<T$, and $b-a\le1$. Let $u_0$ be a bounded uniformly continuous population profile on $\mathbb R$. Assume that the supremum norm contraction coefficient of the globally truncated mild Cauchy map satisfies
--
--   $$
--   |\chi|\frac{2}{\sqrt{4\pi}}\,L_F\,2\sqrt T+(1+L_R)T<1.
--   $$
--
--   Here $L_F$ and $L_R$ are the flux and logistic reaction Lipschitz constants used for truncation at population bound $M$. Write $u(t,\cdot)$ for the mild population fixed point on $[0,T]$ with initial profile $u_0$, extended constantly in time outside this interval by its endpoint values. Assume that $0\le u(t,x)\le M$ for every $t\in[0,T]$ and $x\in\mathbb R$.
--
--   Let $c>0$ exceed the corrected wave speed threshold at the given system parameters. Let $U$ and $V$ be the population and signal profiles of a wave of speed $c$ on $\mathbb R$. Thus $(U,V)$ tends to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$, and the profiles satisfy
--
--   $$
--   U''+cU'-\chi J'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0,\qquad J=U^mV'.
--   $$
--
--   Primes denote spatial differentiation and $J$ is the wave flux. Set $M_\chi=1$ if $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ otherwise. Assume $M_\chi\le M$ and $0<U(y)\le\min\{M_\chi,e^{-\kappa(c)y}\}$ for every $y\in\mathbb R$, where $\kappa(c)$ is the wave tail rate. Assume that $U$ is twice continuously differentiable, that $V$ is twice differentiable, and that $U'$ tends to zero at both spatial infinities. Require $V\ge0$, $|V|\le M_\chi^\gamma$, and $|V'|\le M_\chi^\gamma$ everywhere.
--
--   Let $B_0,D,E,K,F,B$ be real bounds with $B_0,D,F,B\ge0$. Assume pointwise on $\mathbb R$ that $|U'/U|\le B_0$, $|U'|\le D$, $|U''|\le E$, $|J|\le K$, and $|J'|\le F$, with $J$ differentiable everywhere and $J'$ continuous. The shifted reaction $R=U+U(1-U^\alpha)$ is assumed continuous and satisfies $|R|\le B$ everywhere. For each $q>0$ and each $x\in\mathbb R$, assume that $r\mapsto(\partial_x G_r*J)(x+cr)$ is Lebesgue integrable on the time interval from $0$ to $q$. Here $G_r$ is the whole-line heat kernel at time $r>0$ and $*$ denotes spatial convolution.
--
--   Let $0<\eta<1$ and $\eta<(1+|\chi|^{1/6})^{-1}$. Assume that $y\mapsto e^{2\eta y}|u_0(y)-U(y)|^2$ is Lebesgue integrable on $\mathbb R$. With $x$ the moving spatial coordinate, define $\widetilde u(t,x)=u(t,x+ct)$ and set
--
--   $$
--   w(t,x)=e^{\eta x}\bigl(\widetilde u(t,x)-U(x)\bigr),\qquad z(t,x)=\eta w(t,x)+e^{\eta x}\bigl(\partial_x\widetilde u(t,x)-U'(x)\bigr).
--   $$
--
--   Here $w$ is the weighted population perturbation and $z$ is its formal first spatial derivative expression. Conditional on the stated assumptions, there exist maps $W,Z$ from $\mathbb R$ to the real Lebesgue space $L^2(\mathbb R)$ and nonnegative constants $E_0,E_1,H_0,H_1$ with the following properties.
--
--   1. For every $q\in[a,b]$, $W(q)=w(q,\cdot)$ and $Z(q)=z(q,\cdot)$ almost everywhere in space, and $x\mapsto z(q,x)^2$ is Lebesgue integrable on $\mathbb R$.
--   2. For every $q\in[a,b]$, the uniform bounds are $\|W(q)\|_2\le E_0$ and $\|Z(q)\|_2\le E_1$, where $\|\cdot\|_2$ is the $L^2$ norm.
--   3. The map $Z$ is continuous on $[a,b]$ in the $L^2$ norm.
--   4. For every $s\in[a,b]$ and every $t\in[a,b]$, the time increment bounds are
--
--   $$
--   \|W(s)-W(t)\|_2\le H_0|s-t|^\theta,\qquad \|Z(s)-Z(t)\|_2\le H_1|s-t|^\theta,\qquad \theta=\begin{cases}1/2& m=1,\\ \min\{1,m-1\}/2& m>1.\end{cases}
--   $$
--
--   The result supplies whole-line $L^2$ trajectory data for the exponentially weighted population perturbation and its first spatial derivative expression on the specified positive-time interval. It gives uniform norm and time increment estimates on that interval only.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityNaturalCoreConstruction.lean, lines 96-434, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_e7.Def_Chemotaxis_Paper1_Theorem12ConcreteBudget
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.exists_wholeLineCauchyBUCMildFixedPoint_weighted_population_H1_trajectory_data
    (p : CMParams)
    {M T L a b Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hL0 : 0 < L) (hLa : L < a) (hab : a ≤ b) (hbT : b < T)
    (hdiam : b - a ≤ 1)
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
    ∃ W X : ℝ → WholeLineRealL2, ∃ EW EWx HW HWx : ℝ,
      0 ≤ EW ∧ 0 ≤ EWx ∧ 0 ≤ HW ∧ 0 ≤ HWx ∧
      (∀ q ∈ Set.Icc a b,
        (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedPopulation eta (coMovingPath c u) U q)) ∧
      (∀ q ∈ Set.Icc a b,
        (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedPopulationX eta (coMovingPath c u) U q)) ∧
      (∀ q ∈ Set.Icc a b, Integrable (fun x : ℝ =>
        weightedPopulationX eta (coMovingPath c u) U q x ^ 2)) ∧
      (∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW) ∧
      (∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx) ∧
      ContinuousOn X (Set.Icc a b) ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖W s - W t‖ ≤ HW *
          |s - t| ^ forcingTimeExponent p) ∧
      ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖X s - X t‖ ≤ HWx *
          |s - t| ^ forcingTimeExponent p := by sorry
