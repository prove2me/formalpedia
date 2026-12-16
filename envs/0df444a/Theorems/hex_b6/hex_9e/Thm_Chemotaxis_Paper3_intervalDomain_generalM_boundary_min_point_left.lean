-- Prove2me | Theorems.hex_b6.hex_9e.Thm_Chemotaxis_Paper3_intervalDomain_generalM_boundary_min_point_left
-- name    : Chemotaxis.Paper3.intervalDomain_generalM_boundary_min_point_left
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:10:57.919962+00:00
-- url     : https://prove2.me/theorems/b69e788a-b440-522b-ac5b-f53c9457a91c
-- title:
--   Conditional time derivative bound at a left endpoint minimum in nonlinear chemotaxis
-- statement:
--   Let $N$ be the positive integer dimension parameter of the model, and work on the spatial interval $[0,1]$. Let $\alpha>0$ be the logistic damping exponent, $\gamma>0$ the chemical production exponent, $m>0$ the density exponent in the chemotactic flux, $\mu>0$ the chemical decay rate, $\nu>0$ the chemical production coefficient, $a\ge 0$ the linear growth rate, and $b\ge 0$ the logistic damping coefficient. Assume that the chemotactic sensitivity coefficient satisfies $\chi_0\ge 0$ and that the sensitivity decay exponent satisfies $\beta\ge 1$.
--
--   Let $u$ and $v$ be real-valued functions of real time and position in $[0,1]$, representing cell density and chemical concentration, respectively. Assume they form a classical solution for $0<s<T$, where $s$ denotes time and $T>0$ is the terminal time. At each such time, $u(s,x)>0$ and $v(s,x)\ge 0$ for every $x\in[0,1]$. Both spatial profiles are $C^2$ on $(0,1)$, both time traces are $C^1$ on $(0,T)$ at each $x\in[0,1]$, and the time derivative of $u$ is jointly continuous on $(0,T)\times(0,1)$. At every such time and every interior point $x\in(0,1)$, the equations are $u_s=u_{xx}-\chi_0\partial_x\bigl(u^m v_x/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts and $\partial_x$ denote differentiation in the indicated variables. Both functions satisfy homogeneous Neumann conditions at $x=0$ and $x=1$ for every $s\in(0,T)$, with the spatial derivatives taken from within the interval.
--
--   Fix a time $t$ with $0<t<T$. Conditional on $u(t,0)\le u(t,y)$ for every interior position $y\in(0,1)$, the ordinary time derivative at the fixed left endpoint satisfies
--
--   $$
--   a\,u(t,0)-b\,u(t,0)^{1+\alpha}-\chi_0\mu(\beta-1)^{\beta-1}\beta^{-\beta}u(t,0)^m\le \partial_t u(t,0).
--   $$
--
--   The factor $(\beta-1)^{\beta-1}$ is taken to be $1$ at $\beta=1$.
--
--   This inequality gives a scalar lower bound on the time derivative of the density at the fixed left endpoint at a time when its value is no greater than any interior value. It is not an inequality for the time derivative of a spatial minimum taken over moving locations.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPersistenceGeneralMBoundary.lean, lines 137-263, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_53.hex_1a.Def_Chemotaxis_Paper3_IntervalDomainPersistenceGeneralMMinPoint
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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

open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomain_generalM_boundary_min_point_left
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ0 : 0 ≤ p.χ₀) (hβ : 1 ≤ p.β)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmin : ∀ y ∈ Ioo (0 : ℝ) 1,
      intervalDomainLift (u t) 0 ≤ intervalDomainLift (u t) y) :
    generalMLogisticRhs p (intervalDomainLift (u t) 0) ≤
      deriv (fun r => intervalDomainLift (u r) 0) t := by sorry
