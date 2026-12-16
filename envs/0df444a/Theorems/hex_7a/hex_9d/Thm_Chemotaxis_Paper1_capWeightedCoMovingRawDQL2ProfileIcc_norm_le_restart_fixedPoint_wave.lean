-- Prove2me | Theorems.hex_7a.hex_9d.Thm_Chemotaxis_Paper1_capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave
-- name    : Chemotaxis.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:25:10.84666+00:00
-- url     : https://prove2.me/theorems/7a9d4e07-ae22-553d-b1a1-8a864c16fc81
-- title:
--   Conditional positive-time restart estimate for a weighted quotient in the traveling frame
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real chemotaxis parameter tuple, where $m\ge1$ is the flux exponent, $\alpha\ge1$ is the logistic exponent, $\gamma\ge1$ is the elliptic source exponent, and $\chi$ is the sensitivity. All scalar parameters below are real. Assume $M,T,B_{\rm rel},D_U,X_0,F\ge0$, $0\le\eta<1$, $0<|h|\le1$, and $0<a<r\le T$. Here $M$ is the population ceiling, $T$ is the trajectory horizon, $a$ is the restart time, $r$ is the observation time, $h$ is the spatial increment, and $X_0$ and $F$ bound the quotient and value norms of the perturbation. Set $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$ on $\mathbb R$, where $\eta$ is the exponential rate and $R\in\mathbb R$ is the cap location. For a spatial profile $f$, let $\delta_h f(x)=(f(x+h)-f(x))/h$ and $Qf=\eta f+\delta_h f$.
--
--   The estimate is conditional on the following trajectory, wave, and energy assumptions. Let $u_0\in\mathrm{BUC}(\mathbb R)$, the space of bounded uniformly continuous real functions with the supremum norm. Let $u$ be the continuous $\mathrm{BUC}(\mathbb R)$-valued trajectory on $[0,T]$ given by the truncated whole-line Cauchy mild fixed point with datum $u_0$ and population ceiling $M$. Assume its supremum-distance contraction rate is strictly less than one, namely
--   $$
--   |\chi|\frac{2}{\sqrt{4\pi}}L_J\,2\sqrt T+(1+L_f)T<1,
--   $$
--   where $L_J$ and $L_f$ are the flux and logistic reaction Lipschitz coefficients entering this rate at ceiling $M$. Require $u(s,x)\in[0,M]$ for every $s\in[0,T]$ and every $x\in\mathbb R$.
--
--   Let $U_w,V_w\colon\mathbb R\to\mathbb R$ be the population and signal profiles of a wave of speed $c>0$. Primes denote derivatives in the spatial profile coordinate $x$. Require $U_w(x)>0$ for every $x$, the limits $(U_w,V_w)\to(1,1)$ as $x\to-\infty$ and $(U_w,V_w)\to(0,0)$ as $x\to+\infty$, and the equations at every $x\in\mathbb R$
--   $$
--   U_w''+cU_w'-\chi (U_w^mV_w')'+U_w(1-U_w^\alpha)=0,
--   \qquad V_w''-V_w+U_w^\gamma=0.
--   $$
--   Assume $0<U_w(x)\le\min\{M_\chi,e^{-\kappa(c)x}\}$ at every $x$, where $\kappa(c)$ is the speed-dependent rate in the upper tail bound and $M_\chi=1$ for $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ otherwise. Require $M_\chi\le M$. Assume $U_w$ is continuous and differentiable, $U_w'$ is continuous and differentiable and tends to zero at both spatial infinities, and $V_w$ and $V_w'$ are differentiable everywhere. At every $x$, require $V_w(x)\ge0$, $|V_w(x)|\le M_\chi^\gamma$, and $|V_w'(x)|\le M_\chi^\gamma$.
--
--   Write $J_w=U_w^mV_w'$ for the wave flux and $S_w=U_w+U_w(1-U_w^\alpha)$ for the shifted wave reaction. Let $D,E,K_{\rm flux},F_D,B$ be bounds for $|U_w'|,|U_w''|,|J_w|,|J_w'|,|S_w|$ respectively, holding at every spatial point, with $D,F_D,B\ge0$. Require $U_w''$ and $S_w$ to be continuous and $J_w$ to be differentiable everywhere with continuous derivative. For every $x\in\mathbb R$, require the function of elapsed time $q$ obtained by applying the whole-line Cauchy heat-gradient operator at time $q$ to $J_w$ and evaluating at $x+cq$ to be Lebesgue interval integrable on $[0,r-a]$. For every $x$ require $|\delta_hU_w(x)|\le D_U$, and for every $x$ and every $\theta\in[0,1]$ require $|\delta_hU_w(x)|\le B_{\rm rel}[\theta U_w(x+h)+(1-\theta)U_w(x)]$.
--
--   For each $s\in[0,r]$, put $W_s(x)=u(s,x+cs)-U_w(x)$ and let $P(s)$ be the real $L^2(\mathbb R)$ profile represented by $\sqrt w\,QW_s$. Require, for every such $s$, that $w|W_s|^2$ and $w|QW_s|^2$ be Lebesgue integrable, with $\int_{\mathbb R}w|W_s|^2\,dx\le F^2$ and $\int_{\mathbb R}w|QW_s|^2\,dx\le X_0^2$.
--
--   Write $G$ for the capped mild propagation bound at $(\eta,c,T)$ and $k=2/\sqrt{4\pi}$, where $\pi$ is the circle constant. Let $A_J$ and $C_J$ be the quotient and value energy coefficients for the flux estimate at $(p,M,\eta)$ and $(p,M,B_{\rm rel},D_U,\eta,h)$ respectively. Let $A_S$ and $C_S$ be the corresponding shifted reaction coefficients at $(p,M)$ and $(p,M,\eta,D_U)$ respectively. For the elapsed time $q$ and the input quotient norm $X$, use the homogeneous, flux, and reaction majorants
--   $$
--   \begin{aligned}
--   H(q)&=\bigl[2G\eta+e^\eta(2G\eta+2Gkq^{-1/2})\bigr]F,\\
--   \mathcal J(X,q)&=(2G\eta+2Gkq^{-1/2})(\sqrt{A_J}\,X+\sqrt{C_J}\,F),\\
--   \mathcal S(X)&=2G(\sqrt{A_S}\,X+\sqrt{C_S}\,F).
--   \end{aligned}
--   $$
--   The conditional estimate at time $r$ is
--   $$
--   \|P(r)\|_2\le H(r-a)+|\chi|\int_a^r\mathcal J(\|P(s)\|_2,r-s)\,ds+\int_a^r\mathcal S(\|P(s)\|_2)\,ds,
--   $$
--   where $\|\cdot\|_2$ denotes the Lebesgue $L^2(\mathbb R)$ norm and $s$ is the integration time.
--
--   The estimate controls the capped quotient at the observation time by the homogeneous contribution from the positive restart time and by separate flux and shifted reaction contributions over the intervening time interval.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityRawDQPDEOneStep.lean, lines 461-652, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_b1.hex_fe.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIccProfile
import Definitions.hex_c6.hex_06.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQPDEOneStep
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
open scoped BoundedContinuousFunction Interval RealInnerProductSpace
open Chemotaxis

theorem Chemotaxis.Paper1.capWeightedCoMovingRawDQL2ProfileIcc_norm_le_restart_fixedPoint_wave
    (p : CMParams)
    {M T Brel DU eta R c h a r X0 F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hBrel : 0 ≤ Brel) (hDU : 0 ≤ DU)
    (heta0 : 0 ≤ eta) (heta1 : eta < 1)
    (hh : h ≠ 0) (habs : |h| ≤ 1)
    (ha : 0 < a) (har : a < r) (hrT : r ≤ T)
    (hX0 : 0 ≤ X0) (hF : 0 ≤ F)
    (u₀ : WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
    (hTW : IsTravelingWave p c Uw Vw)
    (hbound : HasWaveUpperTailBound p c Uw)
    (hreg : TravelingWaveRegularity p c Uw Vw)
    (hMChi : MChi p ≤ M)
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
    (hgrad_int : ∀ x, IntervalIntegrable
      (fun q : ℝ => movingFrameHeatGradOp c q
        (wholeLineTravelingWaveFlux p Uw Vw) x) volume 0 (r - a))
    (hbase : ∀ x, |(Uw (x + h) - Uw x) / h| ≤ DU)
    (hrelative : ∀ x, ∀ theta ∈ Set.Icc (0 : ℝ) 1,
      |(Uw (x + h) - Uw x) / h| ≤
        Brel * (theta * Uw (x + h) + (1 - theta) * Uw x))
    (hvalue : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2))
    (hraw : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x =>
      capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2))
    (hraw_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |eta * ((wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (x + c * s) - Uw x) +
          spatialDifferenceQuotient h (fun y =>
            (wholeLineBUCTrajectoryExtend hT
              (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
                (y + c * s) - Uw y) x| ^ 2) ≤ X0 ^ 2)
    (hvalue_energy : ∀ s ∈ Set.Icc (0 : ℝ) r,
      (∫ x : ℝ, capWeight eta R x *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    let Traj := wholeLineCauchyBUCMildFixedPoint p hM hT u₀ hsmall
    let W := wholeLineTravelingWavePopulationBUC p hTW hbound hreg
    let hr0 : 0 ≤ r := ha.le.trans har.le
    let hraw' : ∀ s ∈ Set.Icc (0 : ℝ) r, Integrable (fun x : ℝ =>
        capWeight eta R x *
          |rawSpatialDifferenceQuotient eta h (fun y =>
            (wholeLineBUCTrajectoryExtend hT Traj s).1 (y + c * s) -
              W.1 y) x| ^ 2) volume := by
      intro s hs
      exact hraw s hs
    let hP2 := capWeightedCoMovingRawDQBUCHistoryIcc_sq_integrable
      hT hr0 eta R c h heta0 Traj W hraw'
    let P := capWeightedCoMovingRawDQL2ProfileIcc
      hT hr0 eta R c h heta0 Traj W hP2
    ‖P r‖ ≤ rawDQHomogeneousMajorant eta c T (r - a) F +
      |p.χ| * (∫ s in a..r,
        rawDQFluxMajorant p M Brel DU eta c T h ‖P s‖ F (r - s)) +
      ∫ s in a..r,
        rawDQReactionMajorant p M DU eta c T ‖P s‖ F := by sorry
