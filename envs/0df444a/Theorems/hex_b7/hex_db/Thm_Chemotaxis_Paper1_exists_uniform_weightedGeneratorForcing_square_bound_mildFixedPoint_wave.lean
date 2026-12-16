-- Prove2me | Theorems.hex_b7.hex_db.Thm_Chemotaxis_Paper1_exists_uniform_weightedGeneratorForcing_square_bound_mildFixedPoint_wave
-- name    : Chemotaxis.Paper1.exists_uniform_weightedGeneratorForcing_square_bound_mildFixedPoint_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:38.048203+00:00
-- url     : https://prove2.me/theorems/b7db8fcc-2901-5c1c-82bf-bcd974bd1220
-- title:
--   Conditional uniform squared bounds for the exponentially weighted generator forcing
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be real exponents for chemotactic mobility, logistic reaction and signal production, respectively, and let $\chi\in\mathbb R$ be the chemotactic coefficient. Assume $\chi\ne0$. Let $M\ge0$ be the upper endpoint of the density strip, let $T\ge0$ be the time horizon and let $a,b\in\mathbb R$ satisfy $0<a\le b<T$. Let the real exponential weight exponent $\eta$ satisfy $0<\eta<1$ and $\eta<1/(1+|\chi|^{1/6})$. For bounded uniformly continuous real initial data $u_0$ on $\mathbb R$, assume that the supremum-norm contraction coefficient of the globally truncated whole-line mild map, $|\chi|(2/\sqrt{4\pi})L_J(2\sqrt T)+(1+L_R)T$, is strictly less than one. Here $L_J$ is the truncated flux Lipschitz bound at strip height $M$ and $L_R$ is the logistic reaction Lipschitz bound for exponent $\alpha$ at that height. Write $u(s,x)$ for the resulting mild fixed point at time $s$ and laboratory position $x$, extended constantly in time outside $[0,T]$ by the respective endpoint values. Assume $0\le u(s,x)\le M$ for every $s\in[0,T]$ and $x\in\mathbb R$. At each time $s$, let $v(s,\cdot)$ be the bounded whole-line elliptic signal associated with $u(s,\cdot)$ by $-v_{xx}(s,x)+v(s,x)=u(s,x)^\gamma$.
--
--   Let $U,V\colon\mathbb R\to\mathbb R$ be the density and signal profiles of a traveling wave with real speed $c>0$ strictly above the corrected required speed for the given parameters at their actual value of $\chi$. With primes denoting spatial derivatives, set $J=U^m V'$ and $R(z)=z(1-z^\alpha)$ for nonnegative density $z$. The profiles satisfy $U''+cU'-\chi J'+R(U)=0$ and $V''-V+U^\gamma=0$ on $\mathbb R$. They tend to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$. For every $y\in\mathbb R$, assume $0<U(y)\le\min\{M_\chi,e^{-\kappa(c)y}\}$, where $\kappa(c)$ is the speed-dependent exponential rate in the upper tail bound, $M_\chi=1$ if $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ if $\chi>0$. Assume $M_\chi\le M$. The profile $U$ is continuously differentiable, $U'$ is differentiable and tends to zero at both infinities, and $V$ and $V'$ are differentiable. For every $y\in\mathbb R$, assume $V(y)\ge0$, $|V(y)|\le M_\chi^\gamma$ and $|V'(y)|\le M_\chi^\gamma$.
--
--   Let $L,D,E,K,Q,B$ be real bounds with $L,D,Q,B\ge0$. For every $y\in\mathbb R$, assume $|U'(y)/U(y)|\le L$, $|U'(y)|\le D$, $|U''(y)|\le E$, $|J(y)|\le K$, $|J'(y)|\le Q$ and $|U(y)+R(U(y))|\le B$. Assume $U''$ is continuous, $J$ is differentiable everywhere with continuous derivative, and the shifted reaction $U+R(U)$ is continuous. For every $q>0$ and $x\in\mathbb R$, assume that $r\mapsto(\mathcal H'_r J)(x+cr)$ is Lebesgue interval integrable from $0$ to $q$, where $r$ is elapsed time and $\mathcal H'_r$ denotes the whole-line Cauchy heat-gradient operator. Finally, assume that $y\mapsto e^{2\eta y}|u_0(y)-U(y)|^2$ is Lebesgue integrable on $\mathbb R$.
--
--   Write $\widetilde u(s,x)=u(s,x+cs)$ and $\widetilde v(s,x)=v(s,x+cs)$ for the density and signal in the coordinate moving at speed $c$. Define the weighted forcing $G$ by
--   $$
--   G(s,x)=e^{\eta x}\Bigl[-\chi\,\partial_x\bigl(\widetilde u(s,x)^m\partial_x\widetilde v(s,x)-J(x)\bigr)+R(\widetilde u(s,x))-R(U(x))\Bigr],
--   $$
--   where $\partial_x$ denotes spatial differentiation at fixed time. Under these additional assumptions, there is a real $C\ge0$ such that for every $s\in[a,b]$ both conclusions hold.
--
--   1. The function $x\mapsto G(s,x)^2$ is Lebesgue integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}G(s,x)^2\,dx\le C,
--   $$
--   where $dx$ denotes Lebesgue measure.
--
--   The result controls the time slices of the forcing paired with the exponentially conjugated moving-frame heat generator. One constant bounds the squared spatial $L^2$ norm of this forcing throughout the prescribed interval $[a,b]$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingWindowNatural.lean, lines 147-339, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_cc.hex_41.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingTrajectory
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.exists_uniform_weightedGeneratorForcing_square_bound_mildFixedPoint_wave
    (p : CMParams)
    {M T a b Blog eta c D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta)
    (heta_one : eta < 1) (hetaCap : eta < stabilityWeightCap p)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
    (hlog : ∀ y, |deriv Uw y / Uw y| ≤ Blog)
    (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hB : 0 ≤ B)
    (hUd : ∀ y, |deriv Uw y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv Uw) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv Uw)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p Uw Vw y| ≤ Kflux)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p Uw Vw) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p Uw Vw)
      (deriv (wholeLineTravelingWaveFlux p Uw Vw) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p Uw Vw)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p Uw y| ≤ B)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p Uw))
    (hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 q)
    (hdata_full : Integrable (fun y : ℝ => Real.exp (2 * eta * y) *
      |u₀.1 y - Uw y| ^ 2)) :
    let Uc := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let u : ℝ → ℝ → ℝ := fun s x =>
      (wholeLineBUCTrajectoryExtend hT Uc s).1 x
    let v : ℝ → ℝ → ℝ := fun s => frozenElliptic p (u s)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc a b,
      Integrable (fun x : ℝ =>
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) Uw Vw s x ^ 2) ∧
      (∫ x : ℝ,
        weightedGeneratorForcing p eta
          (coMovingPath c u) (coMovingPath c v) Uw Vw s x ^ 2) ≤ C := by sorry
