-- Prove2me | Theorems.hex_ae.hex_a0.Thm_Chemotaxis_Paper3_conjugateMildM_chemFlux_deriv_positiveTime_explicit
-- name    : Chemotaxis.Paper3.conjugateMildM_chemFlux_deriv_positiveTime_explicit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:04:03.335393+00:00
-- url     : https://prove2.me/theorems/aea0728f-6fa8-59a1-a93b-a11271a49946
-- title:
--   Conditional positive-time interior derivative bound for the chemotaxis flux with nonlinear mobility
-- statement:
--   Let $I=[0,1]$ and let $\mathcal P=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the model parameters. Here $N$ is a positive integer parameter, $\alpha>0$ is the reaction exponent parameter, $\gamma>0$ is the signal production exponent, $m>0$ is the mobility exponent, $\mu>0$ is the signal decay coefficient, $\nu>0$ is the signal production coefficient, $\chi_0$ is an unrestricted real chemotactic sensitivity, $a,b\geq 0$ are the reaction coefficients, and $\beta\geq 0$ is the signal attenuation exponent. Let $u$ be a mild solution in the conjugate Neumann heat kernel formulation with datum $u_0\colon I\to\mathbb R$ and time horizon $T>0$. Assume that $u$ is jointly measurable in time and space, has continuous spatial slices at positive solution times, and satisfies $|u(t,x)|\leq M$ and $u(t,x)\geq c$ for every $0<t\leq T$ and $x\in I$, where $M,c>0$. The estimate is conditional on the extension of $u_0$ by zero outside $I$ being bounded in absolute value by $M$ at every real point and almost everywhere strongly measurable for Lebesgue measure restricted to $I$.
--
--   For a spatial density $w$, let $v_w$ be its elliptically resolved signal with homogeneous Neumann boundary conditions at $0$ and $1$. The flux on $I$ is $Q(w)=w^m v_w'/(1+v_w)^\beta$, where the prime denotes spatial differentiation. For every time $t$ with $\tau\leq t\leq T$, where $\tau>0$ is a time delay, and then every spatial point $x\in(0,1)$,
--   $$
--   \bigl|\partial_x[Q(u(t,\cdot))](x)\bigr|
--   \leq L_m U G+M^m L+M^m\beta G^2.
--   $$
--   Here $u(t,\cdot)$ is the density slice at time $t$ and $\partial_x$ denotes the ordinary spatial derivative of the lifted flux at the interior point $x$. The constant $L_m$ is the Lipschitz bound for the mobility power $r\mapsto r^m$ on $[c,M]$, and $U$ is the positive-time spatial derivative bound for the nonlinear-mobility mild solution determined by $\mathcal P,c,M,T,\tau$. The signal gradient bound is $G=2\nu M^\gamma(\sum_{k=0}^\infty g_k^2)^{1/2}$, with $g_k$ the gradient weight for mode $k$ of the Neumann elliptic resolver. The constant $L$ is the corresponding weak signal Laplacian bound for model parameters $\mathcal P$ and density ceiling $M$.
--
--   The estimate controls the spatial divergence of the eliminated chemotaxis flux uniformly at positive times in the open interval. It gives no endpoint derivative estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMExplicitPositiveTimeC1.lean, lines 686-911, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e8.hex_8f.Def_Chemotaxis_Paper3_IntervalDomainMExplicitPositiveTimeC1
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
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

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Filter Set Topology
open Chemotaxis.IntervalDomain (intervalMeasure intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel weightedHeatHessConst)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted chemFlux_div_lipschitz_with_massLip chemFluxMLifted_abs_le_of_pos_slice
  chemFluxMLifted_uncurry_measurable chemFluxMLifted_integrable_of_pos_slice
  chemFluxMLifted_continuousOn_Icc_of_pos_slice chemFluxMLifted_endpoint_zero
  chemFluxMLifted_endpoint_one)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn) in

theorem Chemotaxis.Paper3.conjugateMildM_chemFlux_deriv_positiveTime_explicit
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {tau : ℝ} (htau : 0 < tau) :
    ∀ t, tau ≤ t → t ≤ D.T → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |deriv (chemFluxMLifted p (D.u t)) x| ≤
        paper3ChemFluxMDerivPositiveTimeConstant
          p D.c D.M D.T tau := by sorry
