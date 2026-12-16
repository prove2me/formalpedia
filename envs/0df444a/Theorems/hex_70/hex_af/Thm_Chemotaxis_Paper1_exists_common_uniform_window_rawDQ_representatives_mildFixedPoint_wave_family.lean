-- Prove2me | Theorems.hex_70.hex_af.Thm_Chemotaxis_Paper1_exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family
-- name    : Chemotaxis.Paper1.exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:48.950149+00:00
-- url     : https://prove2.me/theorems/70af2c5c-573f-5141-9342-4c5cdb1506a7
-- title:
--   Conditional uniform weighted difference-quotient bounds for a family near a traveling wave
-- statement:
--   Let $m,\alpha,\gamma\ge1$ be the mobility, logistic reaction and signal production exponents, and let $\chi\in\mathbb R$ be the chemotactic sensitivity. Work on $\mathbb R$ with no finite spatial boundary. Let $M,T\ge0$ be the truncation level and time horizon, let $0<a$ and $b\le T$ specify the common time window $[a,b]$, and let $0<\eta<1$ and $F\ge0$ be the weight exponent and perturbation bound. For each $i$ in an arbitrary index set $I$, take a bounded uniformly continuous initial datum on $\mathbb R$ and let $u_i$ be its globally truncated mild fixed point on $[0,T]$. The sup-norm contraction coefficient is assumed to satisfy
--   $$
--   |\chi|\frac{2}{\sqrt{4\pi}}L_{\mathrm f}\,2\sqrt T+(1+L_{\mathrm r})T<1,
--   $$
--   where $L_{\mathrm f}$ and $L_{\mathrm r}$ are the flux and logistic reaction Lipschitz coefficients at level $M$, and $\pi$ is the circle constant. Each trajectory is continuous in the bounded uniformly continuous norm, is extended constantly outside $[0,T]$, and satisfies $0\le u_i(s,x)\le M$ for every $i\in I$, $s\in[0,T]$ and $x\in\mathbb R$.
--
--   Let $U,V$ be the density and signal profiles of a wave with speed $c>0$. Assume that $U>0$ everywhere, that $(U,V)$ tends to $(1,1)$ at $-\infty$ and to $(0,0)$ at $+\infty$, and that at every spatial point
--   $$
--   U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0.
--   $$
--   Primes denote spatial derivatives. Put $M_\chi=1$ if $\chi\le0$ and $M_\chi=(1/(1-\chi))^{1/\alpha}$ otherwise. Assume $M_\chi\le M$ and $U(x)\le\min\{M_\chi,e^{-k(c)x}\}$ for every $x$, where $k(c)$ is the wave decay exponent at speed $c$. Assume that $U$ is continuous and differentiable, that $U'$ is continuous and differentiable and tends to zero at both infinities, and that $V$ and $V'$ are differentiable. Require $V(x)\ge0$, $|V(x)|\le M_\chi^\gamma$ and $|V'(x)|\le M_\chi^\gamma$ everywhere.
--
--   This bound is conditional on the wave controls and perturbation estimates below. Let $H,D,P,B\ge0$ and $E,K\in\mathbb R$ be bounds as follows. At every $x$, assume $|U'(x)/U(x)|\le H$, $|U'(x)|\le D$ and $|U''(x)|\le E$, with $U''$ continuous. The flux $J=U^mV'$ is differentiable everywhere, has continuous derivative, and satisfies $|J(x)|\le K$ and $|J'(x)|\le P$. The shifted reaction $U+U(1-U^\alpha)$ is continuous and bounded in absolute value by $B$. For every $q>0$ and $x\in\mathbb R$, assume interval integrability from $0$ to $q$ of the whole-line Cauchy heat-gradient operator at elapsed time $r$ applied to $J$ and evaluated at $x+cr$. For every $i\in I$ and $s\in[0,T]$, the co-moving perturbation $f_{i,s}(x)=u_i(s,x+cs)-U(x)$ satisfies that $e^{2\eta x}|f_{i,s}(x)|^2$ is Lebesgue integrable on $\mathbb R$ with integral at most $F^2$.
--
--   There exists a single $C\ge0$ such that for every $i\in I$, every $\tau\in[a,b]$ and every pair of nonnegative integers $N,n$, there is a real $Z\in L^2(\mathbb R)$ with the following properties. Set $h_n=1/(n+1)$ and $W_N(x)=e^{2\eta x}/(1+e^{2\eta(x-N)})$, the cap at location $N$.
--
--   1. The representative satisfies
--   $$
--   Z(x)=\sqrt{W_N(x)}\left(\eta f_{i,\tau}(x)+\frac{f_{i,\tau}(x+h_n)-f_{i,\tau}(x)}{h_n}\right)\qquad\text{for Lebesgue almost every }x\in\mathbb R.
--   $$
--   2. Its norm satisfies $\|Z\|_{L^2(\mathbb R)}\le C$.
--
--   The result supplies a bound independent of the family member, the time within the window, the cap location and the difference step. The conclusion concerns finite difference quotients and does not itself assert convergence to a spatial derivative.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityLateH1WindowNatural.lean, lines 239-519, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
import Definitions.hex_a3.hex_83.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRawDQIdentity
import Definitions.hex_13.hex_73.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityRestart
import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.exists_common_uniform_window_rawDQ_representatives_mildFixedPoint_wave_family
    (p : CMParams) {ι : Type*}
    {M T a b Blog eta c F D E Kflux FD B : ℝ}
    (hM : 0 ≤ M) (hT : 0 ≤ T)
    (ha : 0 < a) (hbT : b ≤ T)
    (hBlog : 0 ≤ Blog) (heta : 0 < eta) (heta_one : eta < 1)
    (hF : 0 ≤ F)
    (datum : ι → WholeLineBUC)
    (hsmall : wholeLineCauchyBUCMildRate p M T < 1)
    (hstrip : ∀ i, ∀ z : Set.Icc (0 : ℝ) T, ∀ x,
      (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall z).1 x ∈
        Set.Icc (0 : ℝ) M)
    {Uw Vw : ℝ → ℝ}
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
    (hfull : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun x : ℝ => Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ∧
      (∫ x : ℝ, Real.exp (2 * eta * x) *
        |(wholeLineBUCTrajectoryExtend hT
            (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall) s).1
              (x + c * s) - Uw x| ^ 2) ≤ F ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ tau ∈ Set.Icc a b, ∀ N n : ℕ,
      ∃ Z : WholeLineRealL2,
        ((Z : ℝ → ℝ) =ᵐ[volume] fun x =>
          capWeightSqrt eta (N : ℝ) x *
            rawSpatialDifferenceQuotient eta ((1 : ℝ) / (n + 1))
              (fun y =>
                (wholeLineBUCTrajectoryExtend hT
                  (wholeLineCauchyBUCMildFixedPoint p hM hT (datum i) hsmall)
                    tau).1 (y + c * tau) - Uw y) x) ∧
        ‖Z‖ ≤ C := by sorry
