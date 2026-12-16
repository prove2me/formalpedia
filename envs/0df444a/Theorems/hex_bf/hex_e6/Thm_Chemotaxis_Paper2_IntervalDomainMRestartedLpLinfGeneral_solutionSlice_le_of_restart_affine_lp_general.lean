-- Prove2me | Theorems.hex_bf.hex_e6.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_solutionSlice_le_of_restart_affine_lp_general
-- name    : Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.solutionSlice_le_of_restart_affine_lp_general
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:59.482395+00:00
-- url     : https://prove2.me/theorems/bfe6d44a-1283-589d-be35-c7fb2060d0ba
-- title:
--   Conditional explicit supremum bound shortly after a restart time from a uniform $L^P$ bound, for a chemotaxis system on the unit interval
-- statement:
--   Let $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b\ge 0$ and $\beta\ge 0$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Let $T>0$. A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and these are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Put $\vartheta=\sum_{n\in\mathbb Z}e^{-n^{2}}$ and $K=\vartheta/\sqrt{\pi}$. For $Q>1$ put $\kappa_Q=\tfrac12+\tfrac1{2Q}\in(\tfrac12,1)$ and $c_Q=(\sqrt2\,K)^{1/Q}\sqrt{2/\pi}$.
--
--   Let $(u,v)$ be a positive classical solution on $(0,T)$. Let $t_0>0$ be a restart time and $h\ge 0$ a window length with $t_0+h<T$. Let $P>1$ and $Q>1$ satisfy $mQ=P$ and $\gamma\le P$. Let $C\in\mathbb R$ be a constant such that
--   $$
--   \int_0^1 u(\tau,z)^{P}\,dz\le C\qquad\text{for every }\tau\in(0,T).
--   $$
--   Let $r$ satisfy $0<r\le h\le 1$. Then for every $x\in[0,1]$
--
--   $$
--   u(t_0+r,x)\le \bigl(K r^{-1/2}\bigr)^{1/P}(C+1)^{1/P}
--   +|\chi_0|\,c_Q\,2\nu\,(C+1)^{1+1/Q}\,\frac{r^{\,1-\kappa_Q}}{1-\kappa_Q}
--   +a\,K^{1/P}(C+1)^{1/P}\,\frac{r^{\,1-\frac1{2P}}}{1-\frac1{2P}} .
--   $$
--
--   The three terms on the right are, in order, a term of size $r^{-1/(2P)}$ coming from the $L^P$ bound, a chemotactic term proportional to $|\chi_0|\,\nu$, and a growth term proportional to $a$. The right-hand side depends only on $r$, $P$, $Q$, $C$ and the parameters, and not on $x$.
--
--   The result is a conditional pointwise upper bound, valid under the assumed $L^P$ bound that is uniform in time on $(0,T)$, for a positive classical solution at the time $t_0+r$ with $0<r\le h\le 1$ after an arbitrary restart time $t_0$. It converts an integral bound on the density into an explicit supremum bound with quantitative dependence on $r$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMRestartedLpLinfGeneral.lean, lines 271-378, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_22.hex_93.Def_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf

theorem Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.solutionSlice_le_of_restart_affine_lp_general
    {p : CM2Params} {T a h r P Q C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hP : 1 < P) (hQ : 1 < Q) (hmQ : p.m * Q = P)
    (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    intervalDomainLift (u (a + r)) x ≤
      (fullHeatShortConstant * r ^ (-(1 / 2 : ℝ))) ^ (1 / P) *
          (C + 1) ^ (1 / P) +
        |p.χ₀| *
          (conjugateLpLinftyConstant Q *
            ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / Q)) *
            (r ^ (1 - conjugateLpLinftyTheta Q) /
              (1 - conjugateLpLinftyTheta Q))) +
        p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
          (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by sorry
