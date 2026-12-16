-- Prove2me | Theorems.hex_78.hex_77.Thm_Chemotaxis_Paper2_conjugateMildM_logisticDuhamel_hasDerivAt_time
-- name    : Chemotaxis.Paper2.conjugateMildM_logisticDuhamel_hasDerivAt_time
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:36.01113+00:00
-- url     : https://prove2.me/theorems/787792fb-86db-5595-bf6e-c49fc18850bd
-- title:
--   Time derivative of the logistic Duhamel term of a bounded mild solution of a chemotaxis system on the unit interval
-- statement:
--   Let $m,\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--
--   For $t>0$ let $G_t(z)=(4\pi t)^{-1/2}e^{-z^2/(4t)}$ be the heat kernel on $\mathbb R$ and let
--   $$
--   K_t(x,y)=\sum_{k\in\mathbb Z}\bigl(G_t(x-y+2k)+G_t(x+y+2k)\bigr),\qquad x,y\in\mathbb R,
--   $$
--   be the Neumann heat kernel of $[0,1]$ obtained by the method of images. For $f:\mathbb R\to\mathbb R$ put $(S(t)f)(x)=\int_0^1K_t(x,y)f(y)\,dy$ and $(B(t)f)(x)=-\int_0^1\partial_yK_t(x,y)\,f(y)\,dy$. For a function $g$ on $[0,1]$ write $\tilde g:\mathbb R\to\mathbb R$ for its extension by zero.
--
--   For $f$ on $[0,1]$ let $c_0(f)=\int_0^1f(y)\,dy$ and $c_k(f)=2\int_0^1f(y)\cos(k\pi y)\,dy$ for $k\ge1$ be its cosine coefficients. For a function $w$ on $[0,1]$ define the signal profile and its spatial derivative by
--   $$
--   R[w](x)=\sum_{k\ge0}\frac{c_k(\nu w^{\gamma})}{\mu+k^2\pi^2}\cos(k\pi x),\qquad R'[w](x)=-\sum_{k\ge0}\frac{c_k(\nu w^{\gamma})}{\mu+k^2\pi^2}\,k\pi\sin(k\pi x),
--   $$
--   so that $R[w]$ is the Neumann solution of $-v''+\mu v=\nu w^{\gamma}$ on $[0,1]$ and $R'[w]$ is its derivative. Define for all $y\in\mathbb R$ the chemotactic flux and the logistic source by
--   $$
--   Q[w](y)=\frac{\tilde w(y)^{m}\,R'[w](y)}{\bigl(1+\widetilde{R[w]}(y)\bigr)^{\beta}},\qquad L[w](y)=\tilde w(y)\bigl(a-b\,\tilde w(y)^{\alpha}\bigr).
--   $$
--   Both vanish outside $[0,1]$. No sign condition on $w$ is imposed, and powers of real numbers are understood through the standard extension of the real power function. For $u_0:[0,1]\to\mathbb R$ and a trajectory $w:\mathbb R\times[0,1]\to\mathbb R$ with time slices $w(s,\cdot)$ define the Duhamel map
--   $$
--   \Phi[w](t,x)=(S(t)\tilde u_0)(x)-\chi_0\int_0^t\bigl(B(t-s)\,Q[w(s,\cdot)]\bigr)(x)\,ds+\int_0^t\bigl(S(t-s)\,L[w(s,\cdot)]\bigr)(x)\,ds ,
--   $$
--   which is the right-hand side of the integral formulation $u=\Phi[u]$ of the system above.
--
--   Let $u_0:[0,1]\to\mathbb R$ be an initial datum. Let $T>0$, $M>0$, $c>0$ and let $u:\mathbb R\times[0,1]\to\mathbb R$ be a trajectory such that the following hold.
--
--   1. $u=\Phi[u]$ on $(0,T]\times[0,1]$, that is, $u(t,x)=\Phi[u](t,x)$ for all $t\in(0,T]$ and $x\in[0,1]$.
--
--   2. $c\le u(t,x)$ and $|u(t,x)|\le M$ for all $t\in(0,T]$ and $x\in[0,1]$.
--
--   3. For each $t\in(0,T]$ the function $u(t,\cdot)$ is continuous on $[0,1]$, and the function $(t,y)\mapsto\widetilde{u(t,\cdot)}(y)$ is Borel measurable on $\mathbb R^2$.
--
--   4. $|u_0(x)|\le M$ for all $x\in[0,1]$.
--
--   Assume in addition that $|\tilde u_0(y)|\le M$ for every $y\in\mathbb R$ and that $\tilde u_0$ is Lebesgue measurable on $[0,1]$. Let $t\in(0,T)$ and $x\in[0,1]$. Then the function
--   $$
--   \tau\longmapsto \int_0^{\tau}\bigl(S(\tau-s)\,L[u(s,\cdot)]\bigr)(x)\,ds
--   $$
--   is differentiable at $\tau=t$, and its derivative is
--   $$
--   \int_0^{t}\partial_z^{2}\Bigl[\bigl(S(t-s)\,L[u(s,\cdot)]\bigr)(z)\Bigr]_{z=x}\,ds+L[u(t,\cdot)](x).
--   $$
--   Here $z\mapsto (S(t-s)L[u(s,\cdot)])(z)$ is defined for all real $z$ by the kernel formula, and $\partial_z^2$ denotes its second derivative, so that the formula also applies at the endpoints $x=0$ and $x=1$.
--
--   The result is the Leibniz-type differentiation of the logistic part of the Duhamel formula. The derivative splits into the integral of the second spatial derivatives of the heat-evolved source, which is the diffusion applied to this part of the solution, and the source term at the current time, which is the reaction contribution. It is the differentiation step used to verify that the integral solution satisfies the differential equation in the time variable.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildLogisticTimeDerivative.lean, lines 218-325, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.conjugateMildM_logisticDuhamel_hasDerivAt_time
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalFullSemigroupOperator (tau - s)
          (logisticLifted p (D.u s)) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalFullSemigroupOperator (t - s)
          (logisticLifted p (D.u s)) z) y) x) +
        logisticLifted p (D.u t) x) t := by sorry
