-- Prove2me | Theorems.hex_c4.hex_77.Thm_Chemotaxis_Paper3_intervalDomainM_entropy_hasDerivAt
-- name    : Chemotaxis.Paper3.intervalDomainM_entropy_hasDerivAt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:46.195785+00:00
-- url     : https://prove2.me/theorems/c477a0a5-a8db-5567-8402-85c60057dc02
-- title:
--   Time differentiability of the entropy functional along a classical solution of a chemotaxis system on the unit interval
-- statement:
--   Let $\chi_0\in\mathbb R$, $\alpha,\gamma,m,\mu,\nu>0$, $a,b\ge 0$ and $\beta\ge 0$ be parameters.
--
--   On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$
--
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Big(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Big)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma},
--   $$
--
--   with homogeneous Neumann conditions at $x=0$ and $x=1$. Here $\chi_0$ is the chemotactic sensitivity, $m$ the exponent of the density in the flux, $\beta$ the saturation exponent of the signal, $a$ and $b$ the growth and crowding rates, $\alpha$ the crowding exponent, $\mu$ the signal decay rate, $\nu$ the signal production rate and $\gamma$ the production exponent.
--
--   For $T>0$, a pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold.
--
--   1. $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$.
--
--   2. For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives. The functions $u$, $v$, $u_t$ and $v_t$ are jointly continuous on $(0,T)\times[0,1]$.
--
--   3. The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$.
--
--   4. For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   Let $T>0$ and let $(u,v)$ be a positive classical solution on $(0,T)$. Let $u_*>0$ and let $\kappa\in\mathbb R$ be an arbitrary entropy parameter, not tied to the exponent $m$ of the system. Define the entropy density and the entropy functional
--   $$
--   h_\kappa(s)=\int_{u_*}^{s}\Big(1-\Big(\frac{u_*}{\tau}\Big)^{2\kappa-1}\Big)\,d\tau,\qquad \mathcal F(s)=\int_0^1h_\kappa\big(u(s,x)\big)\,dx .
--   $$
--   Then for every $t\in(0,T)$ the function $\mathcal F$ is differentiable at $t$ and
--   $$
--   \mathcal F'(t)=\int_0^1\Big(1-\Big(\frac{u_*}{u(t,x)}\Big)^{2\kappa-1}\Big)\,u_t(t,x)\,dx .
--   $$
--
--   The result is a differentiation-under-the-integral identity for the entropy functional along a classical solution, at every time in $(0,T)$. It states differentiability together with the formula for the derivative and does not use the equations of the system beyond the regularity and positivity contained in the notion of classical solution.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyTimeDerivative.lean, lines 170-279, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_entropy_hasDerivAt
    {p : CM2Params} {T m uStar t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : Chemotaxis.Paper2.IsPaper2ClassicalSolution intervalDomainM p T u v)
    (huStar : 0 < uStar) (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => chemotaxisEntropyFunctional intervalDomain m uStar u s)
      (intervalDomain.integral (fun x =>
        chemotaxisEntropyIntegrand m uStar (u t x) *
          intervalDomain.timeDeriv u t x)) t := by sorry
