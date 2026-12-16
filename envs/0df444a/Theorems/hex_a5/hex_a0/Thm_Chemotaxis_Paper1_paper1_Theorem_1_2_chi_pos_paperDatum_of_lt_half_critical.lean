-- Prove2me | Theorems.hex_a5.hex_a0.Thm_Chemotaxis_Paper1_paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical
-- name    : Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:45:08.465801+00:00
-- url     : https://prove2.me/theorems/a5a00940-e9fd-5680-8c72-897405ea45be
-- title:
--   Conditional nonlinear stability of traveling waves in the positive critical chemotaxis regime
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic saturation, and signal production, respectively. Let $\chi$ be the chemotactic sensitivity and assume
--   $$
--   0<\chi<\tfrac12,\qquad \chi<\min\left\{1,\frac{2m+2\gamma}{m^2+m+2\gamma}\right\},\qquad \alpha=m+\gamma-1.
--   $$
--   The result is conditional on the wave regularity, tail behavior, and initial datum hypotheses specified below.
--
--   1. There exist a speed threshold family $C$ from $\mathbb R$ to $\mathbb R$ and real constants $A,B\ge 0$. Write $q=1+|\chi|^{1/6}$ and let $q^{-1}$ be the upper endpoint of the corrected weight interval. The threshold satisfies
--   $$
--   C(\chi)\ge q+q^{-1},\qquad C(\chi)\ge A+2\sqrt{1+B}.
--   $$
--   There exist $K>0$ and $d>0$ such that for every real sensitivity argument $s$ with $|s|<d$,
--   $$
--   \left|C(s)-(\gamma+\gamma^{-1})\right|\le K|s|^{1/6}.
--   $$
--   For every real speed $c>C(\chi)$, the two roots $r_-(c)$ and $r_+(c)$ of the quadratic in the weight variable $r$ given by $r^2-(c-A)r+1+B$ satisfy
--   $$
--   r_\pm(c)=\frac{c-A\pm\sqrt{(c-A)^2-4(1+B)}}{2},\qquad r_-(c)<q^{-1}<r_+(c).
--   $$
--
--   For each such speed $c$, take any traveling wave with population profile $U$ and signal profile $V$, both real valued on $\mathbb R$. The wave has $c>0$ and $U(z)>0$ for every wave coordinate $z$. Primes denote derivatives with respect to $z$. The profiles satisfy
--   $$
--   \begin{aligned}
--   U''+cU'-\chi(U^m V')'+U(1-U^\alpha)&=0,\\
--   V''-V+U^\gamma&=0
--   \end{aligned}
--   \qquad \text{on }\mathbb R,
--   $$
--   with $(U,V)\to(1,1)$ as $z\to-\infty$ and $(U,V)\to(0,0)$ as $z\to+\infty$. Assume that $U$ is continuously differentiable, that $U'$ is differentiable and tends to zero at both ends, and that $V$ is twice differentiable. Define $M=(1-\chi)^{-1/\alpha}$ and the exponential decay rate $\kappa=(c-\sqrt{c^2-4})/2$. Assume that for every $z\in\mathbb R$,
--   $$
--   0\le V(z),\qquad |V(z)|\le M^\gamma,\qquad |V'(z)|\le M^\gamma,\qquad 0<U(z)<\min\{M,e^{-\kappa z}\}.
--   $$
--   Assume also that there exists a real rate $\kappa_1$ with $\kappa<\kappa_1<1$ such that
--   $$
--   \lim_{z\to+\infty}e^{(\kappa_1-\kappa)z}\left(\frac{U(z)}{e^{-\kappa z}}-1\right)=0.
--   $$
--   For every real weight exponent $\eta$ with $r_-(c)<\eta<q^{-1}$, take any population datum $u_0$ on $\mathbb R$ that is bounded, uniformly continuous, and nonnegative. Require that there exist $\rho>0$ and $L\in\mathbb R$ such that $u_0(x)\ge\rho$ for every spatial point $x\le L$, and that
--   $$
--   \int_{\mathbb R} e^{2\eta x}|u_0(x)-U(x)|^2\,dx<\infty.
--   $$
--   For every such choice of speed, wave, weight, and datum, there exists a single pair of real-valued functions $u(t,x)$ and $v(t,x)$, representing the population and signal at time $t$ and position $x$, with all of the following properties.
--
--   2. The pair is a global classical Cauchy solution on the line. On every strip $(0,T)\times\mathbb R$ with $T>0$, $u$ is differentiable in time and space and $v$ is differentiable in space, and the equations hold pointwise. Subscripts denote partial derivatives.
--   $$
--   \begin{aligned}
--   u_t&=u_{xx}-\chi\,\partial_x(u^m v_x)+u(1-u^\alpha),\\
--   0&=v_{xx}-v+u^\gamma.
--   \end{aligned}
--   $$
--   The population satisfies $u(0,x)=u_0(x)$ for every $x$. For every $\varepsilon>0$ there is a $\delta>0$ such that $|u(t,x)-u_0(x)|<\varepsilon$ for every $x\in\mathbb R$ and every $0\le t<\delta$. Moreover, $u(t,x)>0$ for all $t>0$ and all $x\in\mathbb R$.
--
--   3. In the moving coordinate $z=x-ct$, the squared population difference weighted by $e^{2\eta z}$ is integrable in $z$ for all sufficiently large $t$, and
--   $$
--   \lim_{t\to\infty}\int_{\mathbb R}e^{2\eta z}|u(t,z+ct)-U(z)|^2\,dz=0.
--   $$
--
--   4. The population converges uniformly to the moving wave. For every $\varepsilon>0$ there exists a time $T_\varepsilon$ such that $|u(t,x)-U(x-ct)|<\varepsilon$ for every $t\ge T_\varepsilon$ and every $x\in\mathbb R$.
--
--   The result gives a sufficient speed threshold and a corrected open interval of weights for conditional convergence of the population to the specified wave without an additional spatial shift. The lower endpoint is the smaller root of the perturbed quadratic and the upper endpoint lies strictly between its roots. Initial closeness is weighted square integrability within the bounded uniformly continuous phase space, not a smallness condition on the weighted norm.
--
--   See also Shen (arXiv 2605.04401v1), Theorem 1.2, PDF p. 8.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosStabilityForPaperData.lean, lines 27-71, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f6.hex_7e.Def_Chemotaxis_Paper1_Theorem12LaboratoryWeightedEnergy
import Definitions.hex_3e.hex_6c.Def_Chemotaxis_Paper1_Theorem12RootObstruction
import Definitions.hex_78.hex_f7.Def_Chemotaxis_Paper1_TravelingWaveEstimates
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem Chemotaxis.Paper1.paper1_Theorem_1_2_chi_pos_paperDatum_of_lt_half_critical
    (p : CMParams) (hregime : StableWaveParameterRegime p)
    (hchi : 0 < p.χ) (hchi_half : p.χ < 1 / 2)
    (hcritical : p.α = p.m + p.γ - 1) :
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
