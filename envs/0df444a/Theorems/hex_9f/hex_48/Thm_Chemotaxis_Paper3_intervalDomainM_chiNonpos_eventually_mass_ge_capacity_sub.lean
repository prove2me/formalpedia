-- Prove2me | Theorems.hex_9f.hex_48.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_eventually_mass_ge_capacity_sub
-- name    : Chemotaxis.Paper3.intervalDomainM_chiNonpos_eventually_mass_ge_capacity_sub
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:12.461925+00:00
-- url     : https://prove2.me/theorems/9f484597-a7cc-5493-aaa4-98df4d87a72c
-- title:
--   Eventual lower bound on the mass by the capacity for positive global bounded solutions with non-attractive chemotaxis
-- statement:
--   Let $m,\alpha,\gamma,\mu,\nu>0$, $a,b\ge 0$, $\beta\ge 0$ and $\chi_0\in\mathbb R$ be fixed parameters. On the unit interval $[0,1]$ consider the system for a density $u$ and a signal concentration $v$ with homogeneous Neumann conditions at $x=0$ and $x=1$
--   $$
--   u_t=u_{xx}-\chi_0\,\partial_x\!\Bigl(\frac{u^{m}\,v_x}{(1+v)^{\beta}}\Bigr)+u\,(a-b\,u^{\alpha}),\qquad 0=v_{xx}-\mu v+\nu u^{\gamma}.
--   $$
--
--   A pair $(u,v)$ of real functions on $(0,T)\times[0,1]$ is called a positive classical solution on $(0,T)$ if the following hold. (a) $u(t,x)>0$ and $v(t,x)\ge 0$ for all $t\in(0,T)$ and $x\in[0,1]$. (b) For each $t\in(0,T)$ the functions $u(t,\cdot)$ and $v(t,\cdot)$ are twice continuously differentiable on $[0,1]$, with one-sided derivatives at the endpoints. For each $x\in[0,1]$ the functions $t\mapsto u(t,x)$ and $t\mapsto v(t,x)$ are differentiable on $(0,T)$ with continuous derivatives $u_t$ and $v_t$, and $u$, $v$, $u_t$, $v_t$ are jointly continuous on $(0,T)\times[0,1]$. (c) The two equations above hold for all $t\in(0,T)$ and $x\in(0,1)$. (d) For each $t\in(0,T)$ the one-sided derivatives satisfy $u_x(t,0)=u_x(t,1)=0$ and $v_x(t,0)=v_x(t,1)=0$.
--
--   A pair $(u,v)$ of real functions on $(0,\infty)\times[0,1]$ is called a positive global bounded solution if it is a positive classical solution on $(0,T)$ for every $T>0$, if there is a constant $M$ with $\sup_{x\in[0,1]}|u(t,x)|\le M$ for all sufficiently large $t$, and if $u(t,x)>0$ for all $t>0$ and $x\in(0,1)$.
--
--   Assume the following.
--
--   1. $\chi_0\le 0$, $a>0$ and $b>0$.
--
--   2. $(u,v)$ is a positive global bounded solution.
--
--   3. $d$ is a real number with
--   $$
--   0<d<u_*,\qquad u_*=\Bigl(\frac{a}{b}\Bigr)^{1/\alpha},
--   $$
--   where $u_*$ is the positive root of $a-b\,u^{\alpha}=0$, that is, the carrying capacity of the logistic source.
--
--   Then there is $t_1$ such that for all $t\ge t_1$
--   $$
--   u_*-d\le\int_0^1 u(t,x)\,dx .
--   $$
--
--   The result states that, when the chemotactic sensitivity is nonpositive and the growth and damping coefficients are both positive, the total mass of every positive global bounded solution is eventually at least the capacity $u_*$ minus any prescribed positive margin $d$ below $u_*$. The time $t_1$ may depend on the solution and on $d$. The statement gives only this lower bound and no upper bound or convergence.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMNegativeSensitivity.lean, lines 796-879, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_87.hex_11.Def_Chemotaxis_Paper3_PersistenceAndStabilityCriteria
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_chiNonpos_eventually_mass_ge_capacity_sub
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {d : ℝ} (hd : 0 < d) (hdc : d < (positiveEquilibrium p ⟨ha, hb⟩).1) :
    ∀ᶠ t in atTop,
      (positiveEquilibrium p ⟨ha, hb⟩).1 - d ≤ intervalDomainM.integral (u t) := by sorry
