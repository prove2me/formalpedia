-- Prove2me | Theorems.hex_af.hex_2a.Thm_Chemotaxis_Paper1_IsTravelingWave_stationary_divergence_mild_spatialDQ_identity
-- name    : Chemotaxis.Paper1.IsTravelingWave.stationary_divergence_mild_spatialDQ_identity
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:37.357214+00:00
-- url     : https://prove2.me/theorems/af2a4609-633d-58ee-85e6-9a113ef08920
-- title:
--   Conditional mild identity for spatial difference quotients of a traveling wave
-- statement:
--   Let $m,\alpha,\gamma,\chi\in\mathbb R$, with $m,\alpha,\gamma\ge1$. They denote the chemotactic mobility exponent, the logistic exponent, the signal production exponent and the chemotactic sensitivity. Let $U$ and $V$ be real-valued population and signal profiles on $\mathbb R$ and let $c>0$ be their wave speed. At every profile coordinate $y\in\mathbb R$, require $U(y)>0$ and the wave equations $U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0$ and $V''-V+U^\gamma=0$, where primes denote spatial derivatives. Require $(U,V)\to(1,1)$ as $y\to-\infty$ and $(U,V)\to(0,0)$ as $y\to+\infty$.
--
--   The identity is conditional on the following additional hypotheses. Write $A$ for the parameter-dependent wave bound and $k$ for the speed-dependent exponential rate in the prescribed upper estimate. For every $y\in\mathbb R$ require $0<U(y)\le\min\{A,e^{-ky}\}$, $V(y)\ge0$, $|V(y)|\le A^\gamma$ and $|V'(y)|\le A^\gamma$. Require $U$ and $U'$ to be continuous and differentiable everywhere, $U'$ to tend to zero as $y\to\pm\infty$, and $V$ and $V'$ to be differentiable everywhere. Let $J=U^mV'$ be the chemotactic flux without its sensitivity factor and let $S=U+U(1-U^\alpha)$ be the reaction shifted by the addition of $U$. Take real bounds $D,E,F,B,R$ with $D,B,R\ge0$. Require $U''$ to be continuous, $J$ to be differentiable everywhere with continuous derivative, and $S$ to be continuous. For every $y$ require $|U'(y)|\le D$, $|U''(y)|\le E$, $|J(y)|\le F$, $|J'(y)|\le B$ and $|S(y)|\le R$.
--
--   Let $q>0$ be the time horizon, let $x\in\mathbb R$ be the evaluation point and let $d\in\mathbb R$ be the spatial increment. Set $\Delta_df(y)=(f(y+d)-f(y))/d$ for $d\ne0$ and $\Delta_0f(y)=0$ for a function $f$ on $\mathbb R$. At positive elapsed time $r$, let $H_c(r)$ be the whole-line heat operator for the generator $\partial_{yy}-1$, evaluated at the spatial argument translated by $cr$. Let $G_c(r)$ be the corresponding heat-gradient operator, obtained by differentiating the heat kernel in its output variable and using the same translation. Here $\partial_{yy}$ denotes the second spatial derivative. Require both $r\mapsto(G_c(r)J)(x)$ and $r\mapsto(G_c(r)J)(x+d)$ to be Lebesgue integrable on $[0,q]$ in the elapsed time variable.
--   $$
--   \Delta_dU(x)=(H_c(q)\Delta_dU)(x)-\chi\int_0^q(G_c(r)\Delta_dJ)(x)\,dr+\int_0^q(H_c(r)\Delta_dS)(x)\,dr.
--   $$
--
--   The identity represents the spatial difference quotient of the stationary population profile by its heat evolution in the moving frame, a heat-gradient integral of the flux quotient and a heat integral of the shifted reaction quotient.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityWaveRestartDQ.lean, lines 11-167, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_0e.hex_c6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularitySpatialDifference
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Set
open scoped BoundedContinuousFunction Interval NNReal
open Chemotaxis

theorem Chemotaxis.Paper1.IsTravelingWave.stationary_divergence_mild_spatialDQ_identity
    (p : CMParams) {c q d x D E F FD R : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V)
    (hq : 0 < q) (hD : 0 ≤ D) (hFD : 0 ≤ FD) (hR : 0 ≤ R)
    (hUd : ∀ y, |deriv U y| ≤ D)
    (hUdd : ∀ y, |deriv (deriv U) y| ≤ E)
    (hUddcont : Continuous (deriv (deriv U)))
    (hflux : ∀ y, |wholeLineTravelingWaveFlux p U V y| ≤ F)
    (hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤ FD)
    (hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y)
    (hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)))
    (hreact : ∀ y, |wholeLineCauchyShiftedReaction p U y| ≤ R)
    (hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U))
    (hgrad_int_x : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q)
    (hgrad_int_xd : IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) (x + d)) volume 0 q) :
    spatialDifferenceQuotient d U x =
      movingFrameHeatOp c q (spatialDifferenceQuotient d U) x +
      (-p.χ) * (∫ r in (0 : ℝ)..q,
        movingFrameHeatGradOp c r
          (spatialDifferenceQuotient d
            (wholeLineTravelingWaveFlux p U V)) x) +
      ∫ r in (0 : ℝ)..q,
        movingFrameHeatOp c r
          (spatialDifferenceQuotient d
            (wholeLineCauchyShiftedReaction p U)) x := by sorry
