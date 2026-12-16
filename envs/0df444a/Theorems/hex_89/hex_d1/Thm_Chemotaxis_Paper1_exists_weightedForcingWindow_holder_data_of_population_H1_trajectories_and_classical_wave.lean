-- Prove2me | Theorems.hex_89.hex_d1.Thm_Chemotaxis_Paper1_exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_classical_wave
-- name    : Chemotaxis.Paper1.exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_classical_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:59:55.439457+00:00
-- url     : https://prove2.me/theorems/89d1bb96-f2cc-58a2-82f1-8c6ca0121357
-- title:
--   Conditional Hölder continuity of exponentially weighted forcing on a positive time window
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be the real exponents for population sensitivity, logistic damping and signal production, respectively, and let $\chi\in\mathbb R$ be the nonzero chemotactic coefficient. Write $R(z)=z(1-z^\alpha)$ for the logistic reaction at population value $z$. Let $(u,v)$ be the population and signal of a classical solution on $(0,T)\times\mathbb R$ with $T>0$. At every interior time and every spatial point, $u$ is differentiable in time and space, $v$ is differentiable in space, and the equations are
--   $$
--   u_t=u_{xx}-\chi\partial_x(u^m v_x)+R(u),\qquad v_{xx}-v+u^\gamma=0.
--   $$
--   Subscripts denote partial derivatives. Let $c>0$ strictly exceed the corrected required wave speed for these parameters. Let $U,V$ be the wave population and signal profiles of speed $c$, satisfying
--   $$
--   U''+cU'-\chi(U^mV')'+R(U)=0,\qquad V''-V+U^\gamma=0.
--   $$
--   Primes denote spatial derivatives. The pair $(U,V)$ tends to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$. Write $M_\chi=1$ when $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ when $\chi>0$. Assume $0<U(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$ for every $x\in\mathbb R$, with $\kappa(c)$ the wave tail rate. Assume that $U$ is continuous and differentiable, that $U'$ is continuous and differentiable and tends to zero at both spatial infinities, and that $V$ and $V'$ are differentiable. Assume $V\ge0$ and that each of $|V|$ and $|V'|$ is bounded by $M_\chi^\gamma$. In addition, both $U$ and $V$ are twice continuously differentiable, and $|U'/U|\le B_{\log}$ everywhere for some $B_{\log}\ge0$.
--
--   Let $0<a\le b<T$, $b-a\le1$, $M\ge1$, $M_\chi\le M$ and $0<\eta<1$. For $q\in[a,b]$, write $u_c(q,x)=u(q,x+cq)$ and $v_c(q,x)=v(q,x+cq)$ for the fields in the moving coordinate. At every such $q$ both fields are twice continuously differentiable in $x$, and $0\le u_c(q,x)\le M$ at every $x$. Assume that $v_c(q,\cdot)$ is the whole-line elliptic potential of $u_c(q,\cdot)^\gamma$, obtained by convolution with $x\mapsto e^{-|x|}/2$, the kernel of $(1-\partial_{xx})^{-1}$. For some $H_u\ge0$, assume $|u_c(s,x)-u_c(t,x)|\le H_u|s-t|^{1/2}$ for every $s,t\in[a,b]$ and every $x\in\mathbb R$.
--
--   Define the weighted forcing $G$ and the time exponent $\theta$ by
--   $$
--   G(q,x)=e^{\eta x}\left[-\chi\,\partial_x\bigl(u_c(q,x)^m\partial_xv_c(q,x)-U(x)^mV'(x)\bigr)+R(u_c(q,x))-R(U(x))\right],\qquad
--   \theta=\begin{cases}1/2 & m=1,\\ \min\{1,m-1\}/2 & m>1.\end{cases}
--   $$
--   Assume that $G(q,\cdot)^2$ is Lebesgue integrable for each $q\in[a,b]$. Let $P(q,x)=e^{\eta x}(u_c(q,x)-U(x))$ be the weighted population perturbation, with $\partial_xP(q,x)=\eta P(q,x)+e^{\eta x}(\partial_xu_c(q,x)-U'(x))$. Assume that real $L^2(\mathbb R)$ trajectories $W$ and $X$ represent $P$ and $\partial_xP$, respectively, almost everywhere in space at every $q\in[a,b]$. For nonnegative constants $E_W,E_X,H_W,H_X$, assume $\|W(q)\|_2\le E_W$ and $\|X(q)\|_2\le E_X$ at every $q\in[a,b]$, and $\|W(s)-W(t)\|_2\le H_W|s-t|^\theta$ and $\|X(s)-X(t)\|_2\le H_X|s-t|^\theta$ for every $s,t\in[a,b]$. All $L^2$ classes and norms use Lebesgue measure, and $\|\cdot\|_2$ denotes that norm.
--
--   Let $\mathcal G$ be the $L^2(\mathbb R)$ trajectory of $G$ extended to all real times by using its value at $a$ before $a$ and its value at $b$ after $b$. Under the stated assumptions its properties are as follows.
--
--   1. There exists $H\ge0$ such that
--   $$
--   \|\mathcal G(s)-\mathcal G(t)\|_2\le H|s-t|^\theta\qquad\text{for every }s,t\in[a,b].
--   $$
--   2. The extended trajectory $\mathcal G$ is continuous on $\mathbb R$ in the $L^2$ norm.
--
--   3. At every $q\in[a,b]$, $\mathcal G(q)$ agrees with $G(q,\cdot)$ almost everywhere on $\mathbb R$.
--
--   The result transfers the prescribed time regularity of the weighted population perturbation and its spatial derivative to the actual reaction and flux-divergence forcing for the exponentially conjugated moving heat generator. The Hölder estimate concerns the positive time window, while continuity is asserted for its constant time extension.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityCoefficientWindowNatural.lean, lines 21-297, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6f.hex_d9.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingContinuityNatural
import Definitions.hex_6d.hex_4c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingPowerHolderNatural
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_classical_wave
    (p : CMParams) {M T eta c a b Hu Blog : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {EW EWx HW HWx : ℝ}
    {W X : ℝ → WholeLineRealL2}
    (hab : a ≤ b) (hdiam : b - a ≤ 1)
    (ha : 0 < a) (hbT : b < T)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (hsol : IsClassicalSolution p T u v)
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChi : MChi p ≤ M)
    (hu2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q ∈ Set.Icc a b,
      coMovingPath c v q = frozenElliptic p (coMovingPath c u q))
    (hHu : 0 ≤ Hu)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |coMovingPath c u s x - coMovingPath c u t x| ≤
        Hu * |s - t| ^ (1 / 2 : ℝ))
    (hBlog : 0 ≤ Blog)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hF_sq_phys : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hWrep : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta (coMovingPath c u) U q))
    (hXrep : ∀ q ∈ Set.Icc a b,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hWnorm : ∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW)
    (hXnorm : ∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx)
    (hWmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖W s - W t‖ ≤ HW * |s - t| ^ forcingTimeExponent p)
    (hXmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖X s - X t‖ ≤ HWx * |s - t| ^ forcingTimeExponent p) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab s -
            weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab t‖ ≤
          H * |s - t| ^ forcingTimeExponent p) ∧
      Continuous
        (weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab) ∧
      ∀ q ∈ Set.Icc a b,
        (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q) := by sorry
