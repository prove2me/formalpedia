-- Prove2me | Theorems.hex_b6.hex_8d.Thm_Chemotaxis_Paper2_intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
-- name    : Chemotaxis.Paper2.intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:42.79787+00:00
-- url     : https://prove2.me/theorems/b68d6f42-e8cb-5725-9b19-50c3f8ee0e71
-- title:
--   Conditional weighted signal gradient estimates on the unit interval
-- statement:
--   Let $T>0$ and let $u(t,x)$ and $v(t,x)$ denote the population density and chemical concentration of a classical parabolic–elliptic chemotaxis solution on $[0,1]$. Assume $u(t,x)>0$ and $v(t,x)\geq 0$ for every $0<t<T$ and every $x\in[0,1]$. On $(0,T)\times(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x J+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Here subscripts denote partial derivatives, $J$ is the model chemotactic flux before multiplication by the real coefficient $\chi_0$, and $(1+v)^{-\beta}$ is its signal sensitivity factor with $\beta\geq 0$. The parameters $a,b\geq 0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $\mu,\nu>0$ are the signal decay and production coefficients, and $\gamma>0$ is the production exponent. The model parameter set also includes a positive integer $N$ and a positive exponent $m$, neither of which appears separately in the inequalities. Both $u_x$ and $v_x$ vanish at $x=0$ and $x=1$ for every $0<t<T$.
--
--   The estimates are conditional on a real exponent $q>1$ and a real weight parameter $\eta\geq 0$ chosen independently of the model exponent $\beta$. At each $0<t<T$, write $u$, $v$, and $v_x$ for their spatial profiles at time $t$. Let $A_q$ be the Young inequality coefficient for the elliptic source associated with the model parameters and $q$, and set $M_q=\mu^q(2A_q/\mu)$. Let $W(\eta)$ denote the weight comparison factor for the second estimate. The two conclusions hold at every such time.
--
--   1. The estimate with the weight $v^{-q}$ is
--
--   $$
--   \int_0^1 \frac{|v_x|^{2q}}{v^q}\,dx \leq M_q\int_0^1 u^{\gamma q}\,dx.
--   $$
--
--   2. The estimate with the weight $(1+v)^{-(1+\eta)q}$ is
--
--   $$
--   \int_0^1 \frac{|v_x|^{2q}}{(1+v)^{(1+\eta)q}}\,dx \leq W(\eta)^q M_q\int_0^1 u^{\gamma q}\,dx.
--   $$
--
--   The estimates bound two weighted integrals of the same signal gradient power by the same population moment. The coefficient $M_q$ is independent of the time horizon $T$, and the second inequality includes the additional factor $W(\eta)^q$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainWeightedGradientEstimate.lean, lines 625-763, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_31.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainWeightedGradientEstimate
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

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.intervalDomain_weightedGradientEstimate_of_classical_beta_explicit
    {p : CM2Params} {T q beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hq : 1 < q) (hbeta : 0 ≤ beta) :
    WeightedGradientEstimate intervalDomain q beta p.γ
      (intervalDomainWeightedGradientConstant p q) T u v := by sorry
