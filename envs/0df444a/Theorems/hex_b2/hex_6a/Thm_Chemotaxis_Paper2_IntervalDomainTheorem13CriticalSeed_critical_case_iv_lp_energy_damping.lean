-- Prove2me | Theorems.hex_b2.hex_6a.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed_critical_case_iv_lp_energy_damping
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_case_iv_lp_energy_damping
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:49.751901+00:00
-- url     : https://prove2.me/theorems/b26aade2-e431-5fe6-8536-167ffef4b871
-- title:
--   Conditional $L^P$ energy damping at $\alpha=2m+\gamma-2$
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the cell density and chemical concentration of a classical solution on the unit interval. For every time $0<t<T$, assume $u(t,x)>0$ and $v(t,x)\ge0$ at every $x\in[0,1]$. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote partial derivatives. Both functions satisfy homogeneous Neumann conditions $u_x=v_x=0$ at $x=0,1$ for every $0<t<T$.
--
--   The dimension parameter $N$ is a positive integer, with no additional restriction on it in this estimate on the fixed interval. The flux power $m$, logistic damping exponent $\alpha$, chemical production exponent $\gamma$, chemical decay rate $\mu$, and chemical production coefficient $\nu$ are strictly positive. The growth rate $a$ and logistic damping coefficient $b$ are nonnegative. The chemotactic strength $\chi_0$ is real and has no sign restriction here. This conditional estimate requires the sensitivity exponent to satisfy $\beta\ge\tfrac12$, the critical relation $\alpha=2m+\gamma-2$, and a real energy exponent $P$ satisfying both $P>1$ and $P>2-2m$. It also requires $G_P<b$, where $G_P=(P-1)\chi_0^2\Theta(2\beta-1)H_P/4$, $H_P$ is the critical profile factor for the model parameters at exponent $P$, and $\Theta(z)=z^z(1+z)^{-(1+z)}$ for $z>0$ with $\Theta(0)=1$.
--
--   Write $E_P(t)=\int_0^1|u(t,x)|^P\,dx$ for the energy. Let $D_P$ be the power absorption remainder for the powers $P$ and $P+\alpha$, with lower-power coefficient $a+1$ and higher-power coefficient $b-G_P$. The conclusions are
--
--   1. The time-independent remainder satisfies $D_P\ge0$.
--   2. For every $0<t<T$, the ordinary time derivative of $E_P$ satisfies
--
--   $$
--   \frac{1}{P}\frac{dE_P}{dt}(t)+E_P(t)\le D_P.
--   $$
--
--   The estimate gives an autonomous damping inequality for the $P$-th density moment in the regime where the chemotactic contribution is measured by a coefficient quadratic in $\chi_0$. It applies only at exponents satisfying both stated lower bounds.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalSeed.lean, lines 457-603, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Definitions.hex_15.hex_15.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed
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
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed.critical_case_iv_lp_energy_damping
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbeta : (1 / 2 : ℝ) ≤ p.β)
    (hcrit : p.α = 2 * p.m + p.γ - 2) (hP : 1 < P)
    (hvalid : 2 - 2 * p.m < P)
    (hcoef : criticalCaseIVCoefficient p P < p.b) :
    0 ≤ criticalCaseIVDampingConstant p P ∧
      ∀ t, 0 < t → t < T →
      (1 / P) * deriv (fun τ => intervalDomainLpEnergy P u τ) t +
        intervalDomainLpEnergy P u t ≤ criticalCaseIVDampingConstant p P := by sorry
