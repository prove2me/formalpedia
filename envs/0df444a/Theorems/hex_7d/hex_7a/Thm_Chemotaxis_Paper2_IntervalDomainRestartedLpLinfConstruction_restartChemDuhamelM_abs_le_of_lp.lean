-- Prove2me | Theorems.hex_7d.hex_7a.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_restartChemDuhamelM_abs_le_of_lp
-- name    : Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartChemDuhamelM_abs_le_of_lp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:33.632749+00:00
-- url     : https://prove2.me/theorems/7d7a7379-ce47-5776-91fa-bf3c0f6ff0df
-- title:
--   Conditional bound for the chemotactic Duhamel term on a restart window from a uniform $L^P$ bound, for a chemotaxis system with linear flux on the unit interval
-- statement:
--   Fix parameters $\chi_0\in\mathbb R$, $\alpha,\gamma,\mu,\nu>0$ and $a,b,\beta\ge 0$. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$, where the exponent $m>0$ of the flux is assumed below to equal $1$. For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$. The functions $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Let $g_t(z)=(4\pi t)^{-1/2}e^{-z^{2}/(4t)}$ be the heat kernel on $\mathbb R$ and let
--   $$
--   K(t,x,y)=\sum_{k\in\mathbb Z}\bigl(g_t(x-y+2k)+g_t(x+y+2k)\bigr)
--   $$
--   be the Neumann heat kernel on $[0,1]$. For a function $Q$ on $[0,1]$ put $(\mathcal B(t)Q)(x)=-\int_0^1\partial_yK(t,x,y)\,Q(y)\,dy$. Let $t_0>0$ be a restart time and $h\ge0$ a window length. For $s\in[0,h]$ and $y\in[0,1]$ write $\tilde u(s,y)=u(t_0+s,y)$ and $\tilde v(s,y)=v(t_0+s,y)$, and let
--   $$
--   G(s,y)=\int_0^{y}\bigl(\mu\,\tilde v(s,z)-\nu\,\tilde u(s,z)^{\gamma}\bigr)\,dz,\qquad F(s,y)=\frac{\tilde u(s,y)\,G(s,y)}{(1+\tilde v(s,y))^{\beta}}
--   $$
--   be the signal gradient reconstructed from the elliptic equation and the Neumann condition at $0$, and the resulting chemotactic flux. The chemotactic Duhamel term on the window is
--   $$
--   D(r,x)=\int_0^{r}\bigl(\mathcal B(r-s)F(s,\cdot)\bigr)(x)\,ds,\qquad r\in(0,h],\ x\in[0,1].
--   $$
--
--   Put $\vartheta=\sum_{n\in\mathbb Z}e^{-n^{2}}$ and $K_0=\vartheta/\sqrt\pi$. For $P>1$ put $\theta_P=\tfrac12+\tfrac1{2P}$ and $C_P=(\sqrt2\,K_0)^{1/P}\sqrt{2/\pi}$.
--
--   Let $(u,v)$ be a positive classical solution on $(0,T)$ with $m=1$. Let $t_0>0$ and $h\ge0$ satisfy $t_0+h<T$. Let $P>1$ satisfy $\gamma\le P$, and let $C\in\mathbb R$ be a constant such that
--   $$
--   \int_0^1u(\tau,z)^{P}\,dz\le C\qquad\text{for every }\tau\in(0,T).
--   $$
--   Let $r$ satisfy $0<r\le h\le1$. Then for every $x\in[0,1]$
--
--   $$
--   \bigl|D(r,x)\bigr|\le C_P\,\bigl(2\nu\,(C+1)\,(C+1)^{1/P}\bigr)\,\frac{r^{\,1-\theta_P}}{1-\theta_P}.
--   $$
--
--   The right-hand side does not depend on $x$, and $1-\theta_P=\tfrac12-\tfrac1{2P}>0$.
--
--   The result is a conditional estimate, valid under the assumed time-uniform $L^P$ bound on $u$ with $\gamma\le P$ and $m=1$. It bounds in the supremum norm the chemotactic Duhamel contribution on a window after an arbitrary positive restart time by an explicit multiple of $r^{1-\theta_P}$, which tends to $0$ as $r\to0^{+}$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainRestartedLpToSupBounds.lean, lines 144-249, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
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
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint
open Chemotaxis.IntervalConjugateChemFluxIntegrable (conjugateDuhamel_intervalIntegrable_of_measurable_bound) in

theorem Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartChemDuhamelM_abs_le_of_lp
    {p : CM2Params} {T a h r P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hm : p.m = 1) (hP : 1 < P) (hγP : p.γ ≤ P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |restartChemDuhamelM p a h u v r x| ≤
      conjugateLpLinftyConstant P *
        ((2 * p.ν * (C + 1)) * (C + 1) ^ (1 / P)) *
        (r ^ (1 - conjugateLpLinftyTheta P) /
          (1 - conjugateLpLinftyTheta P)) := by sorry
