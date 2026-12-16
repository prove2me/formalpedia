-- Prove2me | Theorems.hex_d5.hex_60.Thm_Chemotaxis_IntervalDomainExistence_MoserAgmonInequality_agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap
-- name    : Chemotaxis.IntervalDomainExistence.MoserAgmonInequality.agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:56.33737+00:00
-- url     : https://prove2.me/theorems/d5605568-8d89-5565-9abe-39be71464be8
-- title:
--   Conditional time-uniform Agmon absorption from a seed power bound
-- statement:
--   Let $T>0$ and let $u$ and $v$ be a classical population density and chemical concentration on $[0,1]$. For every time $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\geq 0$ for all $x\in[0,1]$. In the interior $0<x<1$, the classical equations are $u_t=u_{xx}-\chi_0\partial_x[u v_x(1+v)^{-\beta}]+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. At both endpoints, $u_x=v_x=0$ for $0<t<T$. Subscripts denote partial derivatives. The real parameters $a,b\geq 0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $\chi_0\in\mathbb R$ is the chemotactic coefficient, and $\beta\geq 0$ is the sensitivity exponent. The chemical decay and production coefficients are $\mu,\nu>0$, and $\gamma>0$ is the production exponent. The positive integer dimension parameter $N$ enters the exponent threshold below. The real parameter $m>0$ does not enter the linear flux.
--
--   Let $\rho>0$ be a real exponent increment and let the real seed exponent $p_0$ satisfy $p_0>\max\{1,\rho N/2\}$. The estimate is conditional on a uniform seed power bound, meaning that there exists a finite real bound $K$ such that $\int_0^1 u(t,x)^{p_0}\,dx\leq K$ for every $t\in(0,T)$. For every real exponent $p\geq p_0$ and every real $\varepsilon>0$, there exists a real constant $C_\varepsilon$, chosen before $t$, such that for every $t\in(0,T)$,
--   $$
--   \int_0^1 u(t,x)^{p+\rho}\,dx
--   \leq \varepsilon\int_0^1 \left|\partial_x\bigl(u(t,x)^{p/2}\bigr)\right|^2\,dx+C_\varepsilon.
--   $$
--
--   The estimate controls the higher power integral by an arbitrarily small prescribed multiple of the squared spatial gradient integral of $u^{p/2}$ and an additive constant uniform in time.
-- source:
--   Chemotaxis/PDE/Interval/MoserAgmonInequality.lean, lines 439-666, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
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

open MeasureTheory Set Filter Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open scoped Interval
open Chemotaxis
open Chemotaxis.IntervalDomainExistence
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality

theorem Chemotaxis.IntervalDomainExistence.MoserAgmonInequality.agmonAbsorbedInterpolationBefore_of_classical_of_lp_bootstrap
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot :
      AbstractLpBootstrapHypothesis intervalDomain u (params.N : ℝ) T rho p0) :
    AgmonAbsorbedInterpolationBefore u T rho p0 := by sorry
