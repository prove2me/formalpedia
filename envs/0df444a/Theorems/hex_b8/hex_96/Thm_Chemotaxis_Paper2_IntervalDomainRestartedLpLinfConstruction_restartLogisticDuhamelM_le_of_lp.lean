-- Prove2me | Theorems.hex_b8.hex_96.Thm_Chemotaxis_Paper2_IntervalDomainRestartedLpLinfConstruction_restartLogisticDuhamelM_le_of_lp
-- name    : Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartLogisticDuhamelM_le_of_lp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:24:40.766528+00:00
-- url     : https://prove2.me/theorems/b896e1ec-4fa1-5574-8645-f15a6e39ee92
-- title:
--   Conditional short-time upper bound for the logistic Duhamel term
-- statement:
--   Let $T>0$ and let $u$ and $v$ be the cell density and chemical concentration of a classical solution on $[0,1]$ up to time $T$. For every $0<t<T$, assume $u>0$ and $v\ge 0$ on the closed interval. In $0<x<1$, the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m v_x/(1+v)^\beta)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. The derivatives are classical, and $u_x=v_x=0$ at both endpoints. The real model parameters are the chemotactic coefficient $\chi_0$, the flux exponent $m>0$, the sensitivity exponent $\beta\ge 0$, the growth and damping coefficients $A,B\ge 0$, the damping exponent $\alpha>0$, the chemical degradation and production rates $\mu,\nu>0$, and the source exponent $\gamma>0$. The parameter set also includes a positive integer dimension parameter $N$, while the spatial domain here is fixed to the unit interval.
--
--   Choose a real restart time $a>0$ and window length $h\ge 0$ with $a+h<T$. The estimate is conditional on a real exponent $P>1$ and a real constant $C$ satisfying $\int_0^1 u(\tau,z)^P\,dz\le C$ for every time $\tau$ with $0<\tau<T$, where $z$ is the spatial integration variable. For relative time $s\in[0,h]$, define $g_s(z)=u(a+s,z)(A-Bu(a+s,z)^\alpha)$. Let $S(\ell)$ denote the heat operator at positive elapsed time $\ell$ given by the full Neumann heat kernel of $[0,1]$, evaluated at real spatial points by its reflected extension. Let $H=\vartheta_1/\sqrt{\pi}$ be the short-time constant for this full kernel, with $\vartheta_1$ its fixed theta factor and $\pi$ the circle constant. For every real $r$ with $0<r\le h\le 1$ and every $x\in\mathbb R$,
--   $$
--   \int_0^r [S(r-s)g_s](x)\,ds \le A H^{1/P}(C+1)^{1/P}\frac{r^{1-1/(2P)}}{1-1/(2P)}.
--   $$
--
--   This is a one-sided pointwise bound on the time-integrated contribution of the logistic reaction, with the short-time factor at elapsed time $r$ given explicitly.
-- source:
--   Chemotaxis/Paper2/IntervalDomainRestartedLpToSupBounds.lean, lines 299-426, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ba.hex_8b.Def_Chemotaxis_Paper2_IntervalDomainMPhysicalRestart
import Definitions.hex_22.hex_93.Def_Chemotaxis_Paper2_IntervalDomainRestartedLpLinf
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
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
open scoped Topology Interval ENNReal
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainRestartedLpLinf
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalNeumannFullKernel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.IntervalDomainRestartedLpLinfConstruction.restartLogisticDuhamelM_le_of_lp
    {p : CM2Params} {T a h r P C : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hP : 1 < P)
    (hpower : ∀ τ, 0 < τ → τ < T →
      intervalDomainM.integral (fun z => (u τ z) ^ P) ≤ C)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (x : ℝ) :
    restartLogisticDuhamelM p a h u r x ≤
      p.a * fullHeatShortConstant ^ (1 / P) * (C + 1) ^ (1 / P) *
        (r ^ (1 - 1 / (2 * P)) / (1 - 1 / (2 * P))) := by sorry
