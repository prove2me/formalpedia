-- Prove2me | Theorems.hex_ac.hex_53.Thm_Chemotaxis_Paper2_intervalDomain_weightedSignal_gradient_bound
-- name    : Chemotaxis.Paper2.intervalDomain_weightedSignal_gradient_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:33.658459+00:00
-- url     : https://prove2.me/theorems/ac53f45d-1748-535d-bc5d-db36d5f6756e
-- title:
--   Conditional bound for the sensitivity-weighted signal gradient
-- statement:
--   Let $T>0$ and let $u(t,x)$ and $v(t,x)$ denote the population density and chemical concentration of a classical parabolic–elliptic chemotaxis solution on $[0,1]$. Assume $u(t,x)>0$ and $v(t,x)\geq 0$ for every $0<t<T$ and every $x\in[0,1]$. On $(0,T)\times(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x J+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Here subscripts denote partial derivatives, $J$ is the model chemotactic flux before multiplication by the real coefficient $\chi_0$, and $(1+v)^{-\beta}$ is its signal sensitivity factor with $\beta\geq 0$. The parameters $a,b\geq 0$ are the growth and damping coefficients, $\alpha>0$ is the damping exponent, $\mu,\nu>0$ are the signal decay and production coefficients, and $\gamma>0$ is the production exponent. The model parameter set also includes a positive integer $N$ and a positive exponent $m$, neither of which appears separately in the bound. Both $u_x$ and $v_x$ vanish at $x=0$ and $x=1$ for every $0<t<T$.
--
--   The bound is conditional on a real exponent $P$ satisfying $P>1$ and $P>\beta$. There exists a constant $C>0$ such that for every $0<t<T$, with $u$, $v$, and $v_x$ evaluated at that time,
--
--   $$
--   \int_0^1 v^{P-1}(1+v)^{-\beta}|v_x|^2\,dx \leq C\int_0^1 u^{\gamma(P+1)}(1+v)^{-\beta}\,dx.
--   $$
--
--   The bound controls the squared signal gradient with weight $v^{P-1}(1+v)^{-\beta}$ by a population moment weighted by the signal sensitivity factor. A single constant $C$ applies throughout the open time interval $(0,T)$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainProposition23.lean, lines 572-689, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.intervalDomain_weightedSignal_gradient_bound
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hP : 1 < P) (hbetaP : p.β < P) :
    ∃ Cgrad > 0, ∀ t, 0 < t → t < T →
      (∫ x in (0 : ℝ)..1,
        intervalDomainLift (v t) x ^ (P - 1) *
          (1 + intervalDomainLift (v t) x) ^ (-p.β) *
            deriv (intervalDomainLift (v t)) x ^ 2) ≤
        Cgrad * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (p.γ * (P + 1)) *
            (1 + intervalDomainLift (v t) x) ^ (-p.β)) := by sorry
