-- Prove2me | Theorems.hex_6d.hex_13.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classical_restart_diff_bound
-- name    : Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classical_restart_diff_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:13:21.734734+00:00
-- url     : https://prove2.me/theorems/6d13e4bf-8ae6-5f05-8a26-bff4d9b74c27
-- title:
--   Conditional restart stability for the cell density on the unit interval
-- statement:
--   For $i\in\{1,2\}$, let $(u_i,v_i)$ be a classical solution with cell density $u_i$ and chemical concentration $v_i$ on the closed unit interval $[0,1]$ for $0<t<T_i$, where $T_i>0$ is its terminal time. The functions have classical regularity, with $u_i(t,x)>0$ and $v_i(t,x)\ge 0$ for every such time $t$ and every spatial point $x\in[0,1]$. On $0<x<1$ they satisfy
--
--   $$
--   \partial_t u_i=\partial_{xx}u_i-\chi_0\partial_x\bigl(u_i^m(1+v_i)^{-\beta}\partial_x v_i\bigr)+u_i(A-bu_i^\alpha),\qquad 0=\partial_{xx}v_i-\mu v_i+\nu u_i^\gamma.
--   $$
--
--   Both spatial derivatives $\partial_x u_i$ and $\partial_x v_i$ vanish at $x=0$ and $x=1$ for $0<t<T_i$. The solutions share the same model parameters. The sensitivity coefficient $\chi_0$ is real, the density exponent $m$, logistic exponent $\alpha$, and production exponent $\gamma$ are positive, and the chemical decay and production coefficients $\mu$ and $\nu$ are positive. The growth coefficient $A$, damping coefficient $b$, and sensitivity exponent $\beta$ are nonnegative. The model parameter $N$ is a positive integer and does not enter the interval equations.
--
--   Choose a restart time $a>0$ and a window length $h>0$ with $a+h<T_i$ for both $i$. Assume $0<c\le M$ and, for each elapsed time $s$ with $0<s\le h$ and every $x\in[0,1]$, assume $c\le u_i(a+s,x)$ and $|u_i(a+s,x)|\le M$ for both densities. Let $F(z)=z(A-bz^\alpha)$ be the logistic reaction at a real argument $z$. Assume $L\ge 0$ and $|F(z)-F(w)|\le L|z-w|$ for all real $z,w$ with $|z|\le M$ and $|w|\le M$. Let $e\ge0$ bound the restart discrepancy, so that $|u_1(a,x)-u_2(a,x)|\le e$ for every $x\in[0,1]$.
--
--   Let $K$ be the resolvent-based Lipschitz constant for the flux $u^m(1+v)^{-\beta}\partial_x v$ after elliptic recovery of $v$ from $u$ on the density range $[c,M]$. In terms of the power-function Lipschitz bounds $P_m$ and $P_\gamma$ for the powers $m$ and $\gamma$ on $[c,M]$, and the square-sum norms $R_0$ and $R_1$ of the Neumann elliptic resolvent weights for the value and spatial derivative, respectively, this constant is
--
--   $$
--   K=P_m(2\nu M^\gamma R_1)+M^m(2\nu P_\gamma R_1)+M^m(2\nu M^\gamma R_1)\beta(2\nu P_\gamma R_0).
--   $$
--
--   The estimate is conditional on $q<1$, where $q=|\chi_0|(2\sqrt h/\sqrt\pi)K+hL$ and $1/\sqrt\pi$ is the $L^\infty$ heat-kernel gradient constant. For every elapsed time $r$ with $0\le r\le h$ and every $x\in[0,1]$,
--
--   $$
--   |u_1(a+r,x)-u_2(a+r,x)|\le\frac{e}{1-q}.
--   $$
--
--   The estimate controls the cell-density discrepancy uniformly over the closed restart window by the discrepancy at its initial time, with amplification factor $(1-q)^{-1}$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMClassicalInitialOverlap.lean, lines 77-276, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
import Definitions.hex_f3.hex_96.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds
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

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classical_restart_diff_bound
    {p : CM2Params} {T₁ T₂ a h c M CL e : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (ha : 0 < a) (hh : 0 < h)
    (hahT₁ : a + h < T₁) (hahT₂ : a + h < T₂)
    (hc : 0 < c) (hcM : c ≤ M) (hCL : 0 ≤ CL)
    (hCL_lip : ∀ r s : ℝ, |r| ≤ M → |s| ≤ M →
      |r * (p.a - p.b * r ^ p.α) - s * (p.a - p.b * s ^ p.α)| ≤
        CL * |r - s|)
    (hub₁ : ∀ s, 0 < s → s ≤ h → ∀ x,
      |classicalRestartTrajectoryM a h u₁ s x| ≤ M)
    (huf₁ : ∀ s, 0 < s → s ≤ h → ∀ x,
      c ≤ classicalRestartTrajectoryM a h u₁ s x)
    (hub₂ : ∀ s, 0 < s → s ≤ h → ∀ x,
      |classicalRestartTrajectoryM a h u₂ s x| ≤ M)
    (huf₂ : ∀ s, 0 < s → s ≤ h → ∀ x,
      c ≤ classicalRestartTrajectoryM a h u₂ s x)
    (he : 0 ≤ e) (hdatum : ∀ x, |u₁ a x - u₂ a x| ≤ e)
    (hcontract :
      |p.χ₀| *
          (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
            (2 * Real.sqrt h) * chemFluxMLipschitzConstant p c M) +
        h * CL < 1) :
    ∀ r, 0 ≤ r → r ≤ h → ∀ x : intervalDomainPoint,
      |u₁ (a + r) x - u₂ (a + r) x| ≤
        e / (1 -
          (|p.χ₀| *
              (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
                (2 * Real.sqrt h) * chemFluxMLipschitzConstant p c M) +
            h * CL)) := by sorry
