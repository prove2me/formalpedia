-- Prove2me | Theorems.hex_89.hex_4d.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_Icc
-- name    : Chemotaxis.Paper2.conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_Icc
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:41.158868+00:00
-- url     : https://prove2.me/theorems/894dda4d-6ab8-5e08-9fc0-48bb8d391f76
-- title:
--   Conditional time integrability of the second spatial derivative of the chemotactic kernel term
-- statement:
--   Let $I=[0,1]$. Take a positive integer $N$ and real model parameters satisfying $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\geq0$, with no sign restriction on $\chi_0$. Let $u$ be a mild solution in the conjugate Neumann kernel formulation on $I$ with initial datum $u_0$, continuous spatial slices, and joint measurability in time and space. Let $T>0$ be the terminal time, $M>0$ an upper bound in absolute value, and $c>0$ a lower bound. Assume $|u_0(x)|\leq M$ for every $x\in I$ and $|u(s,x)|\leq M$ and $c\leq u(s,x)$ for every $0<s\leq T$ and every $x\in I$. The conclusion is conditional on the extension of $u_0$ by zero being bounded in absolute value by $M$ at every real point and almost everywhere strongly measurable for Lebesgue measure restricted to $I$.
--
--   At time $s$, let $v_s$ be the chemical concentration obtained by applying the resolvent of $-\partial_{xx}+\mu$ with homogeneous Neumann boundary conditions to $\nu u(s,\cdot)^\gamma$. With tildes denoting extensions by zero and $g_s$ the real-line representation of the chemical gradient, the lifted flux is $Q_s=\widetilde{u(s,\cdot)}^{\,m}g_s/(1+\widetilde v_s)^\beta$. Here $m$ is the density exponent and $\beta$ is the exponent in the sensitivity denominator. Let $B(r)Q(x)=-\int_0^1\partial_y K(r,x,y)Q(y)\,dy$ for a flux $Q$, where $K$ is the Neumann heat kernel on $I$, $r$ is the elapsed time, $x$ is the evaluation point, and $y$ is the integration variable. For every $0<t\leq T$ and every $x\in I$, the function of the integration time $s$ satisfies
--
--   $$
--   s\longmapsto \partial_x^2\bigl[B(t-s)Q_s\bigr](x)\ \in L^1([0,t],ds).
--   $$
--
--   Here $\partial_x^2$ denotes two successive spatial derivatives, and $L^1([0,t],ds)$ denotes Lebesgue integrability in time, including absolute integrability.
--
--   This gives the integrability needed to define the time integral of the second spatial derivative of the kernel term at each point of the closed interval, including at the terminal observation time $t=T$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildPositiveTimeC2.lean, lines 249-372, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Filter
open scoped Topology
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice chemFluxMLifted_continuousOn_Icc_of_pos_slice
  chemFluxMLifted_continuous_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.conjugateMildM_chemDuhamel_secondDeriv_intervalIntegrable_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t ≤ D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable
      (fun s ↦ deriv (fun y ↦ deriv
        (fun z ↦ intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x)
      volume 0 t := by sorry
