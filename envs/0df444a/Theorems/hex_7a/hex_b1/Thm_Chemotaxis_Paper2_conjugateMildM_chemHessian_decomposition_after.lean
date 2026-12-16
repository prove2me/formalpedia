-- Prove2me | Theorems.hex_7a.hex_b1.Thm_Chemotaxis_Paper2_conjugateMildM_chemHessian_decomposition_after
-- name    : Chemotaxis.Paper2.conjugateMildM_chemHessian_decomposition_after
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:03:52.55427+00:00
-- url     : https://prove2.me/theorems/7ab1b5ef-6a99-5107-8819-46408c2b6432
-- title:
--   Conditional decomposition of the spatial Hessian of the chemotaxis integral
-- statement:
--   On $I=[0,1]$, let $u$ be a general-$m$ chemotaxis mild solution in the conjugate Neumann kernel formulation with real-valued initial datum $u_0$ and terminal time $T>0$. Assume that $u$ is jointly measurable, that its spatial slices are continuous for $0<s\le T$, and that $|u(s,x)|\le M$ and $u(s,x)\ge c$ for all such times $s$ and all $x\in I$, where $M>0$ and $c>0$. Assume $|u_0|\le M$ on $I$ and require its zero extension $Eu_0$ to satisfy $|Eu_0(y)|\le M$ for every $y\in\mathbb R$ and to be almost everywhere strongly measurable with respect to Lebesgue measure restricted to $I$. Here $E$ leaves a function unchanged on $I$ and sets it to zero outside $I$. The model parameters are a positive integer $N$ and real coefficients $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$, with $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge0$, and no sign restriction on $\chi_0$.
--
--   For a spatial profile $w$ on $I$, let $Rw$ be the Neumann resolvent profile and let $G_w$ be its spatial gradient as represented on the real line. Write $Q(s,y)=(Eu(s,\cdot)(y))^m G_{u(s,\cdot)}(y)/(1+E(Ru(s,\cdot))(y))^\beta$ for the lifted flux, with density exponent $m$ and denominator exponent $\beta$. Let $Q_*(s,\cdot)$ equal $Q(s,\cdot)$ for $0<s\le T$ and zero otherwise. For a real time cutoff $r$, let $F_r(s,\cdot)$ be the continuous constant extension of the physical flux-divergence representative on $I$ when $r<s<T$, and zero otherwise. The constant extension uses the value at $0$ to the left of $I$ and the value at $1$ to the right.
--
--   For a time lag $h$, let $K(h,x,y)$ be the full Neumann heat kernel on $I$, with homogeneous Neumann boundary conditions. For spatial inputs $f$ and $q$, define the heat propagator by $(S_h f)(x)=\int_0^1 K(h,x,y)f(y)\,dy$ and the conjugate operator by $(B_h q)(x)=-\int_0^1\partial_y K(h,x,y)q(y)\,dy$, where $y$ is the spatial integration variable and $\partial_y$ differentiates the kernel in that variable. Under the stated hypotheses, the following conditional identity holds for all real $r,t$ with $0<r<t<T$ and every $x\in I$.
--   $$
--   \int_0^r \partial_x^2\bigl(B_{t-s}Q_*(s,\cdot)\bigr)(x)\,ds
--   +\int_0^t \partial_x^2\bigl(S_{t-s}F_r(s,\cdot)\bigr)(x)\,ds
--   =\int_0^t \partial_x^2\bigl(B_{t-s}Q(s,\cdot)\bigr)(x)\,ds.
--   $$
--   Here $s$ is the time integration variable, $t-s$ is the propagation lag, and $\partial_x^2$ denotes two successive real-line derivatives in the output position $x$.
--
--   The identity splits the time integral of the conjugate-kernel Hessian into an early contribution driven by the flux itself and a late contribution driven by the flux divergence through the Neumann heat propagator. It retains the spatial derivatives inside the time integrals and applies at both spatial endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildJointTimeDerivativeInterior.lean, lines 336-472, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_86.hex_da.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildJointTimeDerivativeInterior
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
open Chemotaxis.IntervalDomain (constExtend_eq_lift_on_Icc intervalDomainConstExtend intervalDomainLift intervalDomainPoint
  intervalMeasure semigroupOperator_constExtend_eq_lift)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_continuous_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalDomainRegularityBootstrap (unitIntervalCosineHeatSecondValue)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.conjugateMildM_chemHessian_decomposition_after
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀_bound : ∀ y, |intervalDomainLift u₀ y| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {a t x : ℝ} (ha : 0 < a) (hat : a < t) (htT : t < D.T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..a, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalConjugateKernelOperator (t - s)
          (_root_.Chemotaxis.Paper2.jointChemFluxWindowCutoff_from_bdcf17761b D s) z) y) x) +
      ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ ↦ deriv
        (fun z : ℝ ↦ intervalFullSemigroupOperator (t - s)
          (_root_.Chemotaxis.Paper2.jointChemDivLateConstCutoff_from_bdcf17761b D a s) z) y) x =
    ∫ s in (0 : ℝ)..t, deriv (fun y : ℝ ↦ deriv
      (fun z : ℝ ↦ intervalConjugateKernelOperator (t - s)
        (chemFluxMLifted p (D.u s)) z) y) x := by sorry
