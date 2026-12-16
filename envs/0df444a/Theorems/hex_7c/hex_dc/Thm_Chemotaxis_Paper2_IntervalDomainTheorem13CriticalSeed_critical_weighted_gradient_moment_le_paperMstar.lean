-- Prove2me | Theorems.hex_7c.hex_dc.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_weighted_gradient_moment_le_paperMstar
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_weighted_gradient_moment_le_paperMstar
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:18:12.171533+00:00
-- url     : https://prove2.me/theorems/7cdc282f-a12e-557b-9b97-7cb7bdaf96d1
-- title:
--   Weighted chemical gradient estimate by a density moment
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the cell density and chemical concentration of a classical solution on the unit interval. For every time $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\ge0$ at every $x\in[0,1]$. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote partial derivatives. Both functions satisfy homogeneous Neumann conditions $u_x=v_x=0$ at $x=0,1$ for every $0<t<T$.
--
--   The dimension parameter $N$ is a positive integer, with no additional restriction on it in this estimate on the fixed interval. The flux power $m$, logistic damping exponent $\alpha$, chemical production exponent $\gamma$, chemical decay rate $\mu$, and chemical production coefficient $\nu$ are strictly positive. The growth rate $a$, logistic damping coefficient $b$, and sensitivity exponent $\beta$ are nonnegative, and the chemotactic strength $\chi_0$ is real. Fix any $t\in(0,T)$, any real density weight exponent $r>0$, and any real gradient weight parameter $\eta\ge0$, which need not equal $\beta$. Use the moment exponent $s=r+\gamma$ and the elliptic estimate exponent $q=s/\gamma>1$. Then
--
--   $$
--   \int_0^1 u(t,x)^r\frac{|v_x(t,x)|^2}{(1+v(t,x))^{1+\eta}}\,dx
--   \le \Theta(\eta)M_q^{1/q}\int_0^1 u(t,x)^s\,dx.
--   $$
--
--   Here $\Theta(\eta)=\eta^\eta(1+\eta)^{-(1+\eta)}$ for $\eta>0$, with $\Theta(0)=1$. The one-dimensional elliptic moment constant is $M_q=\nu^q\bigl[\frac{8^q}{q}H_q(2^q+\mu^{-q})+\frac{2^{2q}}{(q-1)q^q}\bigr]$, where $H_q$ is the optimal one-dimensional Hessian estimate constant at exponent $q$.
--
--   The estimate controls the spatial integral of the squared chemical gradient with density weight $u^r$ and chemical weight $(1+v)^{-1-\eta}$ by the density moment of order $r+\gamma$ at the same time.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalSeed.lean, lines 80-244, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_ad.hex_c5.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalConstants
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_weighted_gradient_moment_le_paperMstar
    {p : CM2Params} {T t r s beta : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 0 ≤ beta) (hr : 0 < r) (hrs : s = r + p.γ) :
    let q : ℝ := s / p.γ
    (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ r *
          (|deriv (intervalDomainLift (v t)) x| ^ 2 /
            (1 + intervalDomainLift (v t) x) ^ (1 + beta))) ≤
      Theta_beta beta * intervalPaperMstar p q ^ (1 / q) *
        (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ s) := by sorry
