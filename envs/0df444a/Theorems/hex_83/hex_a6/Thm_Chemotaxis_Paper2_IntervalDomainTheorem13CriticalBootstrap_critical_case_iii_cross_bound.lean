-- Prove2me | Theorems.hex_83.hex_a6.Thm_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalBootstrap_critical_case_iii_cross_bound
-- name    : Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.critical_case_iii_cross_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:25:49.665098+00:00
-- url     : https://prove2.me/theorems/83a61b1f-feba-58de-9ee3-9ab6065ee646
-- title:
--   Conditional upper bound for the signed chemotactic cross term at the critical exponent
-- statement:
--   Let $(u,v)$ be a classical solution on $I=[0,1]$ for times $0<t<T$, where $T>0$ is the solution horizon, $u$ is the population density, and $v$ is the chemical concentration. Assume $u>0$ and $v\ge0$ on the closed interval and homogeneous Neumann conditions for both functions at $x=0,1$. In the interior, $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote time or spatial derivatives. The model index $N$ is a positive integer. The flux exponent is $m>0$, the logistic growth and damping coefficients are $a,b\ge0$, and the damping exponent is $\alpha>0$. The signal production exponent is $\gamma>0$, and the signal decay and production coefficients are $\mu,\nu>0$. The estimate is conditional on positive chemotactic sensitivity $\chi_0>0$, nonnegative sensitivity decay exponent $\beta\ge0$, the critical equality $\alpha=m+\gamma-1$, and a real testing exponent $P>1$. For every $0<t<T$,
--
--   $$
--   \chi_0(P-1)\int_0^1\frac{u^{P+m-2}u_xv_x}{(1+v)^\beta}\,dx
--   \le \frac{\chi_0(P-1)}{P-1+m}\bigl(\nu+\Psi(\beta)\mathcal R(P)\bigr)\int_0^1u^{P+\alpha}\,dx.
--   $$
--
--   All functions in the integrals are evaluated at $(t,x)$, where $x$ is the spatial coordinate. The factor $\Psi(\beta)$ depends on the sensitivity decay exponent, and $\mathcal R(P)$ is the critical profile at exponent $P$ for the fixed model parameters. Their explicit formulas are not supplied.
--
--   The estimate bounds the signed chemotactic contribution from above by the same density moment that occurs in the logistic damping term. It does not bound the absolute value of the signed integral.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem13CriticalBootstrap.lean, lines 233-359, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_15.hex_15.Def_Chemotaxis_Paper2_IntervalDomainTheorem13CriticalSeed
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Mathlib.Analysis.InnerProductSpace.NormPow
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
import Mathlib.Topology.Algebra.Order.LiminfLimsup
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

open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalConstants
open Chemotaxis.Paper2.IntervalDomainTheorem13CriticalSeed
open Chemotaxis.Paper2.IntervalDomainTheorem13StrongLogisticConstruction

theorem Chemotaxis.Paper2.IntervalDomainTheorem13CriticalBootstrap.critical_case_iii_cross_bound
    {p : CM2Params} {T P : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hchi : 0 < p.χ₀) (hbeta : 0 ≤ p.β)
    (hcrit : p.α = p.m + p.γ - 1) (hP : 1 < P) :
    ∀ t, 0 < t → t < T →
      p.χ₀ * (P - 1) * lpSignedCrossIntegralM p P u v t ≤
        criticalCaseIIICoefficient p P *
          intervalDomain.integral (fun x => (u t x) ^ (P + p.α)) := by sorry
