-- Prove2me | Theorems.hex_8d.hex_66.Thm_Chemotaxis_Paper2_intervalConjugateDuhamelMapM_initialApproach
-- name    : Chemotaxis.Paper2.intervalConjugateDuhamelMapM_initialApproach
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:40.440778+00:00
-- url     : https://prove2.me/theorems/8d66c34b-18be-5d1d-8b38-8898e996f132
-- title:
--   Conditional uniform initial convergence of the Neumann Duhamel map
-- statement:
--   Let $I=[0,1]$ and let $p=(N,\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta)$ be the model parameter tuple. Here $N$ is a positive integer, $\alpha,\gamma,m,\mu,\nu$ are positive real numbers, $a,b,\beta$ are nonnegative real numbers, and $\chi_0$ is an unrestricted real chemotactic coefficient. The exponent $\alpha$ and the coefficients $a,b$ determine the logistic reaction $R(q)=q(a-bq^\alpha)$. The exponent $\gamma$ and the coefficient $\nu$ determine chemical production, $\mu$ is the chemical decay rate, $m$ is the flux exponent, and $\beta$ is the sensitivity exponent.
--
--   This conditional result assumes a continuous initial density $u_0$ on $I$ and a trajectory $u$ with a mild solution horizon $T>0$. The trajectory satisfies the mild fixed point relation for the map below, is jointly measurable in time and space, and has continuous spatial slices on its positive solution times. Assume that $T,M,c$ are real with $M,c>0$, that $c\le u(t,x)$ and $|u(t,x)|\le M$ whenever $0<t\le T$ and $x\in I$, and that $|u_0(x)|\le M$ for every $x\in I$.
--
--   Write $S(r)$ for the full homogeneous Neumann semigroup on $I$ at elapsed time $r$ and $K(r,x,y)$ for its kernel, where $x$ is the evaluation point and $y$ is the integration variable. The conjugate operator is $B(r)Q(x)=-\int_0^1\partial_y K(r,x,y)Q(y)\,dy$ for a spatial flux $Q$. Write $J_p[u(s,\cdot)]$ for the spatial chemotactic flux determined by the density profile at time $s$. The Duhamel value is $\mathcal D(t,x)=(S(t)u_0)(x)-\chi_0\int_0^t(B(t-s)J_p[u(s,\cdot)])(x)\,ds+\int_0^t(S(t-s)R(u(s,\cdot)))(x)\,ds$. For every real tolerance $\varepsilon>0$ there is a real $\delta>0$ such that
--   $$
--   |\mathcal D(t,x)-u_0(x)|<\varepsilon
--   \qquad\text{for every }0<t<\delta\text{ and every }x\in I.
--   $$
--
--   The result identifies the uniform initial trace of the Duhamel output on the whole closed interval, including both endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildInitialTrace.lean, lines 37-163, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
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
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Filter Topology Set
open scoped BigOperators
open Chemotaxis
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomainM)
open Chemotaxis.IntervalMildPicard (HasContinuousSlices)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_abs_le_of_pos_slice)
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit (ConjugateMildSolutionDataM)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.intervalConjugateDuhamelMapM_initialApproach
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : ConjugateMildSolutionDataM p u₀) :
    ∀ ε, 0 < ε → ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint,
        |intervalConjugateDuhamelMapM p u₀ D.u t x - u₀ x| < ε := by sorry
