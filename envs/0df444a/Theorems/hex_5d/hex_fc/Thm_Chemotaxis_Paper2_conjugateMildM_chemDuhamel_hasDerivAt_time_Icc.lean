-- Prove2me | Theorems.hex_5d.hex_fc.Thm_Chemotaxis_Paper2_conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
-- name    : Chemotaxis.Paper2.conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:43:12.044113+00:00
-- url     : https://prove2.me/theorems/5dfcce09-bd82-5561-aed9-dc15162df8a0
-- title:
--   Conditional time differentiation of the chemotactic Duhamel term on the closed interval
-- statement:
--   Let $I=[0,1]$. Take a positive integer $N$ and real model parameters satisfying $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\geq0$, with no sign restriction on $\chi_0$. Let $u$ be a mild solution in the conjugate Neumann kernel formulation on $I$ with initial datum $u_0$, continuous spatial slices, and joint measurability in time and space. Let $T>0$ be the terminal time, $M>0$ an upper bound in absolute value, and $c>0$ a lower bound. Assume $|u_0(x)|\leq M$ for every $x\in I$ and $|u(s,x)|\leq M$ and $c\leq u(s,x)$ for every $0<s\leq T$ and every $x\in I$. The conclusion is conditional on the extension of $u_0$ by zero being bounded in absolute value by $M$ at every real point and almost everywhere strongly measurable for Lebesgue measure restricted to $I$.
--
--   At time $s$, let $v_s$ be the chemical concentration obtained by applying the resolvent of $-\partial_{xx}+\mu$ with homogeneous Neumann boundary conditions to $\nu u(s,\cdot)^\gamma$. Let $U_s$ and $V_s$ be the extensions by zero of the density slice $u(s,\cdot)$ and of $v_s$, respectively. With $g_s$ the real-line representation of the chemical gradient, the lifted flux is $Q_s=U_s^m g_s/(1+V_s)^\beta$, where $m$ is the density exponent and $\beta$ is the exponent in the sensitivity denominator. Let $B(r)Q(x)=-\int_0^1\partial_y K(r,x,y)Q(y)\,dy$ for a flux $Q$, with $K$ the Neumann heat kernel on $I$, $r$ the elapsed time, $x$ the evaluation point, and $y$ the integration variable. Set $F(\tau,x)=\int_0^\tau B(\tau-s)Q_s(x)\,ds$, where $\tau$ is the upper time variable and $s$ is the integration time.
--
--   For every $0<t<T$ and every $x\in I$, the ordinary time derivative at $\tau=t$ exists and is given by
--
--   $$
--   \begin{aligned}
--   \left.\frac{d}{d\tau}F(\tau,x)\right|_{\tau=t}
--   &=\int_0^t\partial_x^2\bigl[B(t-s)Q_s\bigr](x)\,ds+J_t(x),\\
--   J_t&=mU_t^{m-1}U_t'V_t'(1+V_t)^{-\beta}
--   +U_t^m(\mu V_t-\nu U_t^\gamma)(1+V_t)^{-\beta}
--   -\beta U_t^m(V_t')^2(1+V_t)^{-\beta-1}.
--   \end{aligned}
--   $$
--
--   Here $\partial_x^2$ denotes two successive spatial derivatives. The products defining the source $J_t$ are pointwise, and the primes on $U_t$ and $V_t$ denote ordinary spatial derivatives. The values of $J_t$ at $0$ and $1$ are the continuous extensions of the interior source.
--
--   The identity gives the time derivative at both spatial endpoints as well as in the interior. Its instantaneous term is the continuously extended flux divergence, rather than an assertion about differentiation of the zero-extended flux at the endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildChemTimeDerivativeClosed.lean, lines 367-680, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_78.hex_32.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildChemDivJointContinuity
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

theorem Chemotaxis.Paper2.conjugateMildM_chemDuhamel_hasDerivAt_time_Icc
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {t x : ℝ} (ht : 0 < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun tau : ℝ => ∫ s in (0 : ℝ)..tau,
        intervalConjugateKernelOperator (tau - s)
          (chemFluxMLifted p (D.u s)) x)
      ((∫ s in (0 : ℝ)..t, deriv (fun y : ℝ => deriv
        (fun z : ℝ => intervalConjugateKernelOperator (t - s)
          (chemFluxMLifted p (D.u s)) z) y) x) +
        conjugateMildMChemDivJointRep p D.u t x) t := by sorry
