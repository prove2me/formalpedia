-- Prove2me | Theorems.hex_b1.hex_45.Thm_Chemotaxis_Paper1_paper1_Theorem_1_2_chi_nonpos_paperDatum
-- name    : Chemotaxis.Paper1.paper1_Theorem_1_2_chi_nonpos_paperDatum
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:12.069799+00:00
-- url     : https://prove2.me/theorems/b145a971-1a0b-52be-b7e0-762974cb1a98
-- title:
--   Conditional stability of traveling waves for nonpositive chemotactic sensitivity
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents governing the density dependence of the chemotactic flux, the logistic reaction and the signal production, respectively. Let $\chi\le 0$ be the real chemotactic sensitivity. Assume either $\chi<0$ and $\alpha\le m+\gamma-1$, or $0\le\chi<\chi_*$ and $\alpha=m+\gamma-1$, where $\chi_*=\min\{1,(2m+2\gamma)/(m^2+m+2\gamma)\}$. The system on the spatial line $x\in\mathbb R$ has density $u(t,x)$, signal $v(t,x)$ and time $t$. Subscripts indicate partial derivatives. For $t>0$ the equations are
--   $$
--    u_t=u_{xx}-\chi\,\partial_x(u^m v_x)+u(1-u^\alpha),\qquad v_{xx}-v+u^\gamma=0.
--   $$
--
--   1. There exist a speed threshold family $S\colon\mathbb R\to\mathbb R$ and nonnegative real constants $A,B$ with the following properties. There are $C>0$ and $r>0$ such that for every real sensitivity argument $s$ with $|s|<r$,
--   $$
--    |S(s)-(\gamma+\gamma^{-1})|\le C|s|^{1/6}.
--   $$
--   Set $q=1+|\chi|^{1/6}$ and $H=q^{-1}$. At the fixed sensitivity $\chi$, the threshold satisfies $q+q^{-1}\le S(\chi)$ and $A+2\sqrt{1+B}\le S(\chi)$. For every real speed $c>S(\chi)$, the two roots $r_-(c)$ and $r_+(c)$ of the quadratic $\lambda^2-(c-A)\lambda+1+B$ in the real variable $\lambda$ satisfy
--   $$
--    r_\pm(c)=\frac{c-A\pm\sqrt{(c-A)^2-4(1+B)}}{2},\qquad r_-(c)<H<r_+(c).
--   $$
--
--   2. For the same choices of $S,A,B$, fix any real speed $c>S(\chi)$. Take any real-valued density and signal profiles $U,V$ on $\mathbb R$ that form a traveling wave of positive speed $c$. In the moving coordinate $z=x-ct$, primes denote derivatives with respect to $z$, and the profiles satisfy, at every $z\in\mathbb R$,
--   $$
--    U''+cU'-\chi(U^mV')'+U(1-U^\alpha)=0,\qquad V''-V+U^\gamma=0.
--   $$
--   The wave has $U>0$ everywhere, with $(U,V)\to(1,1)$ as $z\to-\infty$ and $(U,V)\to(0,0)$ as $z\to+\infty$. The conditional stability assertion additionally requires $U$ to be continuous and differentiable everywhere, $U'$ to be continuous and differentiable everywhere and to tend to zero at both spatial infinities, and $V$ and $V'$ to be differentiable everywhere. It requires $V(z)\ge0$, $|V(z)|\le1$ and $|V'(z)|\le1$ for every $z$. With $\kappa=(c-\sqrt{c^2-4})/2$, it also requires the strict bound $0<U(z)<\min\{1,e^{-\kappa z}\}$ for every $z$ and the existence of a real $\kappa_1$ such that
--   $$
--    \kappa<\kappa_1<1,\qquad \lim_{z\to+\infty}e^{(\kappa_1-\kappa)z}\left(\frac{U(z)}{e^{-\kappa z}}-1\right)=0.
--   $$
--   For each such wave, take any real weight exponent $\eta$ in the corrected open interval $r_-(c)<\eta<H$. For every bounded, uniformly continuous, nonnegative initial density $u_0\colon\mathbb R\to\mathbb R$, assume that there are $d>0$ and $L\in\mathbb R$ such that $u_0(x)\ge d$ whenever $x\le L$. Also assume weighted square integrability of its difference from the profile, namely
--   $$
--    \int_{\mathbb R}e^{2\eta x}|u_0(x)-U(x)|^2\,dx<\infty.
--   $$
--   Under these additional assumptions there exist real-valued functions $u,v$ on $\mathbb R^2$ with all of the following properties.
--
--      1. They form a global classical solution on the spatial line. For every $T>0$, at each $(t,x)\in(0,T)\times\mathbb R$, $u$ is differentiable in time and space, $v$ is differentiable in space, and the displayed system holds pointwise. The density is strictly positive for every $t>0$ and $x\in\mathbb R$, satisfies $u(0,x)=u_0(x)$ for every $x$, and has a uniform right initial trace. That is, for every $\varepsilon>0$ there is $\delta>0$ such that $|u(t,x)-u_0(x)|<\varepsilon$ for all $x\in\mathbb R$ and $0\le t<\delta$.
--
--      2. For all sufficiently large $t$, the function $z\mapsto e^{2\eta z}|u(t,z+ct)-U(z)|^2$ is integrable on $\mathbb R$, and
--   $$
--    \lim_{t\to+\infty}\int_{\mathbb R} e^{2\eta z}|u(t,z+ct)-U(z)|^2\,dz=0.
--   $$
--
--      3. The density converges uniformly to the moving profile. For every $\varepsilon>0$ there is a time $T$ such that
--   $$
--    |u(t,x)-U(x-ct)|<\varepsilon\qquad\text{for every }t\ge T\text{ and }x\in\mathbb R.
--   $$
--
--   The result gives a speed threshold and a corrected weight window for conditional stability of an already specified traveling wave. The smaller root of the perturbed quadratic determines the lower endpoint and the cap $H$ determines the upper endpoint. The two convergence conclusions concern the density relative to the specified wave in its moving frame.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.2, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiNonposForPaperData.lean, lines 20-66, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.paper1_Theorem_1_2_chi_nonpos_paperDatum
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : p.χ ≤ 0) :
    ∃ cStarStar : ℝ → ℝ,
      ∃ budget : WaveStabilityBudget p cStarStar,
        StabilitySpeedThresholdFamilyAsymptotic p cStarStar ∧
        stabilitySpeedBaseline p ≤ cStarStar p.χ ∧
        ∀ c : ℝ, cStarStar p.χ < c →
        ∀ U V : ℝ → ℝ,
          IsTravelingWave p c U V →
          TravelingWaveRegularity p c U V →
          HasStrictWaveUpperTailBound p c U →
          (∃ kappaOne, kappa c < kappaOne ∧ kappaOne < 1 ∧
            HasWaveRightTailAsymptotic c kappaOne U) →
          ∀ eta : ℝ, weightRootMinus c budget.A budget.B < eta →
            eta < stabilityWeightCap p →
            ∀ u₀ : ℝ → ℝ,
              PaperNonnegativeInitialDatum u₀ →
              StrictlyPositiveAtLeft u₀ →
              WeightedL2InitialCloseness eta u₀ U →
              ∃ u v : ℝ → ℝ → ℝ,
                IsGlobalCauchySolutionFrom p u₀ u v ∧
                CoMovingWeightedL2Convergence eta c u U ∧
                UniformMovingFrameConvergence c u U := by sorry
