-- Prove2me | Theorems.hex_bb.hex_91.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time
-- name    : Chemotaxis.Paper2.conjugateMildM_chemDuhamel_hasDerivAt_time
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:41.449816+00:00
-- url     : https://prove2.me/theorems/bb9113b7-4223-52c8-8040-aeb9f48300c6
-- title:
--   Conditional time differentiation of the chemotactic Duhamel term in the spatial interior
-- statement:
--   Let $I=[0,1]$. Take a positive integer $N$ and real model parameters satisfying $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\geq0$, with no sign restriction on $\chi_0$. Let $u$ be a mild solution in the conjugate Neumann kernel formulation on $I$ with initial datum $u_0$. Assume $u$ has continuous spatial slices and is jointly measurable in time and space. Let $T>0$ be the terminal time, $M>0$ an upper bound in absolute value, and $c>0$ a lower bound, so that $|u_0(x)|\leq M$ for every $x\in I$ and $|u(s,x)|\leq M$ and $c\leq u(s,x)$ for every $0<s\leq T$ and every $x\in I$. The conclusion is conditional on the extension of $u_0$ by zero being bounded in absolute value by $M$ at every real point and almost everywhere strongly measurable for Lebesgue measure restricted to $I$.
--
--   For a spatial profile $w$ on $I$, write $\widetilde w$ for its extension by zero. At time $s$, let $v_s$ be the chemical concentration obtained by applying the resolvent of $-\partial_{xx}+\mu$ with homogeneous Neumann boundary conditions to $\nu u(s,\cdot)^\gamma$. Write $g_s$ for the real-line representation of its spatial gradient and set $Q_s=\widetilde{u(s,\cdot)}^{\,m}g_s/(1+\widetilde v_s)^\beta$. Thus $m$ is the density exponent and $\beta$ is the exponent in the sensitivity denominator. For a flux $Q$, let $B(r)Q(x)=-\int_0^1\partial_y K(r,x,y)Q(y)\,dy$, where $K$ is the Neumann heat kernel on $I$, $r$ is the elapsed time, $x$ is the evaluation point, and $y$ is the integration variable. Define $F(\tau,x)=\int_0^\tau B(\tau-s)Q_s(x)\,ds$, where $\tau$ is the upper time variable and $s$ is the integration time. For every $0<t<T$ and every $x\in(0,1)$, the ordinary time derivative at $\tau=t$ exists and satisfies
--
--   $$
--   \left.\frac{d}{d\tau}F(\tau,x)\right|_{\tau=t}
--   =\int_0^t\partial_x^2\bigl[B(t-s)Q_s\bigr](x)\,ds+Q_t'(x).
--   $$
--
--   Here $\partial_x^2$ denotes two successive spatial derivatives and the prime denotes the spatial derivative of the flux. The identity separates the time derivative of the accumulated chemotactic contribution into the integrated second spatial derivative of the kernel term and the instantaneous flux derivative at an interior point.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildChemTimeDerivative.lean, lines 367-680, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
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
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.conjugateMildM_chemDuhamel_hasDerivAt_time
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x) +
        deriv (chemFluxMLifted p (D.u t)) x) t := by sorry
