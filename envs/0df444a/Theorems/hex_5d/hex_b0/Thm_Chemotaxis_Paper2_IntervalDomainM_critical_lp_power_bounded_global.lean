-- Prove2me | Theorems.hex_5d.hex_b0.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_lp_power_bounded_global
-- name    : Chemotaxis.Paper2.IntervalDomainM.critical_lp_power_bounded_global
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:32.137296+00:00
-- url     : https://prove2.me/theorems/5db0c1c9-6703-59d9-88d7-5a99705b15e2
-- title:
--   Conditional uniform $L^q$ power bound for the linear density flux
-- statement:
--   Let $x\in[0,1]$ denote position and $t$ denote time. Let $u$ be the population density and $v$ the chemical concentration. Assume that for every $T>0$ the same pair $(u,v)$ is a classical solution on $0<t<T$, with $u>0$ and $v\ge 0$ on the closed interval. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts and $\partial_x$ denote partial derivatives. Both fields satisfy homogeneous Neumann conditions $u_x=v_x=0$ at $x=0,1$ for $0<t<T$. The model includes a positive integer parameter $N$ that does not enter these interval equations. The reaction coefficients are $a,b\ge 0$, with $\alpha>0$ the damping exponent. The chemical decay and production coefficients are $\mu,\nu>0$, with $\gamma>0$ the production exponent. The density exponent in the chemotactic flux is $m>0$, the sensitivity exponent is $\beta\ge 0$, and the sensitivity amplitude is the real parameter $\chi_0$.
--
--   Let $u_0$ be bounded and continuous on $[0,1]$ and strictly positive on $(0,1)$. Assume that for every tolerance $\varepsilon>0$ there is a $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ whenever $0<t<\delta$. The bound is conditional on $a=0$ or $b>0$, on $m=1$ and $\beta\ge 1$, and on $0<\chi_0<(2\beta-1)/q$ for the real integrability exponent $q>1$. Under these conditions there exists a real constant $C$ such that
--   $$
--   \int_0^1 u(t,x)^q\,dx\le C\qquad\text{for every }t>0.
--   $$
--
--   The estimate controls the $q$th power of the density's spatial $L^q$ norm by a single constant over all positive times. It is an a priori bound for the assumed global solution, not a global existence assertion.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalGlobalLpSeed.lean, lines 213-350, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.critical_lp_power_bounded_global
    {p : CM2Params} {pExp : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hp : 1 < pExp)
    (hupper : p.χ₀ < (2 * p.β - 1) / pExp) :
    ∃ C, ∀ t, 0 < t →
      intervalDomainM.integral (fun x => (u t x) ^ pExp) ≤ C := by sorry
