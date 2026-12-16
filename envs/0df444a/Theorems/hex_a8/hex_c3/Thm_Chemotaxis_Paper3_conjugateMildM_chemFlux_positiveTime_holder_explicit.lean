-- Prove2me | Theorems.hex_a8.hex_c3.Thm_Chemotaxis_Paper3_conjugateMildM_chemFlux_positiveTime_holder_explicit
-- name    : Chemotaxis.Paper3.conjugateMildM_chemFlux_positiveTime_holder_explicit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:04:08.712508+00:00
-- url     : https://prove2.me/theorems/a8c39259-840d-5a1d-a0be-569c319fa20a
-- title:
--   Conditional positive-time spatial Hölder bound for the chemotaxis flux with nonlinear mobility
-- statement:
--   Let $I=[0,1]$ and let $\mathcal P=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the model parameters. Here $N$ is a positive integer parameter, $\alpha>0$ is the reaction exponent parameter, $\gamma>0$ is the signal production exponent, $m>0$ is the mobility exponent, $\mu>0$ is the signal decay coefficient, $\nu>0$ is the signal production coefficient, $\chi_0$ is an unrestricted real chemotactic sensitivity, $a,b\geq 0$ are the reaction coefficients, and $\beta\geq 0$ is the signal attenuation exponent. Let $u$ be a mild solution in the conjugate Neumann heat kernel formulation with datum $u_0\colon I\to\mathbb R$ and time horizon $T>0$. Assume that $u$ is jointly measurable in time and space, has continuous spatial slices at positive solution times, and satisfies $|u(t,x)|\leq M$ and $u(t,x)\geq c$ for every $0<t\leq T$ and $x\in I$, where $M,c>0$. The estimate is conditional on the extension of $u_0$ by zero outside $I$ being bounded in absolute value by $M$ at every real point and almost everywhere strongly measurable for Lebesgue measure restricted to $I$.
--
--   For a spatial density $w$, let $v_w$ be its elliptically resolved signal with homogeneous Neumann boundary conditions at $0$ and $1$. The flux on $I$ is $Q(w)=w^m v_w'/(1+v_w)^\beta$, where the prime denotes spatial differentiation. Let $0<\theta<1/2$ be a spatial Hölder exponent and let $\tau>0$ be a time delay. For every time $s\in[\tau,T]$ and then every pair of real spatial points $x,y\in I$,
--   $$
--   |Q(u(s,\cdot))(x)-Q(u(s,\cdot))(y)|
--   \leq \bigl(L_m H_u G+M^m H_g+M^m\beta G^2\bigr)|x-y|^\theta.
--   $$
--   Here $u(s,\cdot)$ is the density slice at time $s$, $L_m$ is the Lipschitz bound for the mobility power $r\mapsto r^m$ on $[c,M]$, and $H_u$ is the spatial $\theta$-Hölder bound for the nonlinear-mobility mild solution determined by $\mathcal P,M,T,\theta,\tau$. The signal gradient bound is $G=2\nu M^\gamma(\sum_{k=0}^\infty g_k^2)^{1/2}$, and the spatial $\theta$-Hölder bound for the signal gradient is $H_g=2^{1-\theta}\,2\nu M^\gamma(\sum_{k=0}^\infty h_{\theta,k}^2)^{1/2}$. For mode $k$ of the Neumann elliptic resolver, $g_k$ is its gradient weight and $h_{\theta,k}$ is its gradient Hölder weight at exponent $\theta$.
--
--   The estimate bounds the spatial Hölder seminorm of the nonlinear chemotaxis flux uniformly over the delayed time interval, with both spatial endpoints included.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMExplicitPositiveTimeC1.lean, lines 145-284, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper3.conjugateMildM_chemFlux_positiveTime_holder_explicit
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀)
    (hu₀ : ∀ x, |intervalDomainLift u₀ x| ≤ D.M)
    (hu₀_meas : AEStronglyMeasurable
      (intervalDomainLift u₀) (intervalMeasure 1))
    {theta tau : ℝ} (htheta0 : 0 < theta)
    (hthetaHalf : theta < 1 / 2) (htau : 0 < tau) :
    ∀ s ∈ Set.Icc tau D.T, ∀ a b : ℝ,
      a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      |chemFluxMLifted p (D.u s) a - chemFluxMLifted p (D.u s) b| ≤
        paper3ChemFluxMPositiveTimeHolderConstant
          p D.c D.M D.T theta tau * |a - b| ^ theta := by sorry
