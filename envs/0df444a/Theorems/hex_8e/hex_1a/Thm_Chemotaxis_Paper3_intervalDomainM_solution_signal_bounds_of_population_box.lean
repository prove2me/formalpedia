-- Prove2me | Theorems.hex_8e.hex_1a.Thm_Chemotaxis_Paper3_intervalDomainM_solution_signal_bounds_of_population_box
-- name    : Chemotaxis.Paper3.intervalDomainM_solution_signal_bounds_of_population_box
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:51:54.487537+00:00
-- url     : https://prove2.me/theorems/8e1ac18a-413e-5913-98fb-a3ea17859c00
-- title:
--   Conditional pointwise signal and gradient bounds from population bounds
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the population density and chemical concentration of a classical solution on the unit interval $[0,1]$. For every time $s\in(0,T)$, assume $u(s,x)>0$ and $v(s,x)\ge 0$ for all $x\in[0,1]$. In the interior $0<x<1$, the fields satisfy $u_s=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote partial derivatives. Both fields satisfy homogeneous Neumann conditions at $x=0$ and $x=1$. The dimension parameter $N$ is a positive integer. The real parameters are the chemotactic sensitivity $\chi_0$, the population exponent $m>0$ in the flux, the signal attenuation exponent $\beta\ge 0$, the growth and damping coefficients $a,b\ge 0$, the damping exponent $\alpha>0$, the signal removal and production coefficients $\mu,\nu>0$, and the production exponent $\gamma>0$.
--
--   Fix $t\in(0,T)$ and real bounds $u_{\min}$ and $u_{\max}$. The result is conditional on $u_{\min}\ge 0$ and $u_{\min}\le u(t,y)\le u_{\max}$ for every $y\in[0,1]$. The following three estimates hold together at every $x\in[0,1]$.
--
--   1. The signal is bounded below by the value associated with $u_{\min}$.
--   2. The signal is bounded above by the value associated with $u_{\max}$.
--   3. The magnitude of the spatial signal derivative is bounded by the oscillation of the source allowed by the population bounds. The derivative has the homogeneous Neumann value at the endpoints.
--
--   $$
--   \begin{gathered}
--   \frac{\nu u_{\min}^{\gamma}}{\mu}\le v(t,x)\le \frac{\nu u_{\max}^{\gamma}}{\mu},\\
--   |v_x(t,x)|\le C_{\nabla}\,\nu\bigl(u_{\max}^{\gamma}-u_{\min}^{\gamma}\bigr),\qquad x\in[0,1].
--   \end{gathered}
--   $$
--
--   Here $C_{\nabla}=2\bigl(\sum_{k=0}^{\infty}w_k^2\bigr)^{1/2}$, where $w_k$ is the gradient weight of the unit-interval Neumann resolvent for mode index $k$. The resolvent is the inverse of the signal operator $-\partial_{xx}+\mu$ with homogeneous Neumann conditions.
--
--   The estimate transfers a pointwise population range at a single time into a two-sided pointwise signal range and a uniform bound on the signal derivative at that same time.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMRectangleSignalBounds.lean, lines 37-199, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_39.hex_b9.Def_Chemotaxis_Paper3_IntervalDomainResolverOscillation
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
import Mathlib.Analysis.Complex.RealDeriv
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

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.PDE
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis
open Chemotaxis.Paper3

theorem Chemotaxis.Paper3.intervalDomainM_solution_signal_bounds_of_population_box
    (p : CM2Params) {T t uMin uMax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (huMin : 0 ≤ uMin)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1, uMin ≤ intervalDomainLift (u t) y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ uMax) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      p.ν * uMin ^ p.γ / p.μ ≤ intervalDomainLift (v t) x ∧
      intervalDomainLift (v t) x ≤ p.ν * uMax ^ p.γ / p.μ ∧
      |deriv (intervalDomainLift (v t)) x| ≤
        unitIntervalResolverGradientOscillationConstant p *
          (p.ν * (uMax ^ p.γ - uMin ^ p.γ)) := by sorry
