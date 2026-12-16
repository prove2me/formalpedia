-- Prove2me | Theorems.hex_67.hex_76.Thm_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds_intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
-- name    : Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds.intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:13:12.31284+00:00
-- url     : https://prove2.me/theorems/677668dd-2b69-5096-a28c-59095fd61d46
-- title:
--   Conditional Lipschitz estimate for the nonlinear Duhamel map
-- statement:
--   Let $T>0$, $0<c\le M$, and $C_L\ge0$ be real constants. Let $u_0$ be any real initial profile on $[0,1]$. The logistic reaction is $g(r)=r(a-br^\alpha)$, with growth and damping coefficients $a,b\ge0$ and exponent $\alpha>0$. Assume $|g(r)-g(z)|\le C_L|r-z|$ for every pair of real arguments $r,z$ with $|r|\le M$ and $|z|\le M$, using the real-valued power convention on this full range. Let $u$ and $w$ be real trajectories on $\mathbb R\times[0,1]$. For every $0<s\le T$ and every $x\in[0,1]$, assume $c\le u(s,x)$, $c\le w(s,x)$, $|u(s,x)|\le M$, $|w(s,x)|\le M$, and $|u(s,x)-w(s,x)|\le d$, where $d$ is a real discrepancy bound. Both trajectories have continuous spatial slices for every such $s$, and their spatial zero extensions are jointly measurable on $\mathbb R\times\mathbb R$.
--
--   Write $\Phi_{u_0}$ for the Duhamel map formed from homogeneous Neumann heat evolution of $u_0$, the time integral of the chemotactic flux against the spatially differentiated Dirichlet heat operator with coefficient $-\chi_0$, and the time integral of the logistic reaction against the Neumann heat operator. Here $\chi_0$ is real and unrestricted in sign. For a density slice $f$, the flux is $F_f=f^m v_f'/(1+v_f)^\beta$, where $v_f$ solves $-v_f''+\mu v_f=\nu f^\gamma$ with zero endpoint derivatives on the unit interval. Primes denote spatial derivatives, $m>0$ and $\beta\ge0$ are the flux exponents, $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The positive integer parameter $N$ does not enter the interval operators. For a power exponent $q>0$, put $L_q=q(c^{q-1}+M^{q-1})$. Let $R$ and $G$ be the square roots of the sums over integers $k\ge0$ of the squares of $1/(\mu+(k\pi)^2)$ and $k\pi/(\mu+(k\pi)^2)$, respectively. Set $L_F=L_mG(2\nu M^\gamma)+M^mG(2\nu L_\gamma)+M^mG(2\nu M^\gamma)\beta R(2\nu L_\gamma)$. Conditional on the stated assumptions, for every $0<t\le T$ and every $x\in[0,1]$,
--   $$
--   |\Phi_{u_0}(u)(t,x)-\Phi_{u_0}(w)(t,x)|\le\left[|\chi_0|\frac{2\sqrt{T}}{\sqrt{\pi}}L_F+TC_L\right]d.
--   $$
--
--   The bound quantifies the dependence of the Duhamel map on its input trajectory for a common initial profile. It gives separate coefficients for the flux and reaction contributions and does not assert that their sum is less than one.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMapBounds.lean, lines 255-426, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds.intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
    (p : CM2Params) {u₀ : intervalDomainPoint → ℝ}
    {T M c CL d : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hcM : c ≤ M)
    (hCL : 0 ≤ CL)
    (hCL_lip : ∀ r s : ℝ, |r| ≤ M → |s| ≤ M →
      |r * (p.a - p.b * r ^ p.α) - s * (p.a - p.b * s ^ p.α)| ≤
        CL * |r - s|)
    {u w : ℝ → intervalDomainPoint → ℝ}
    (hub : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x| ≤ M)
    (huf : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ u s x)
    (hwb : ∀ s, 0 < s → s ≤ T → ∀ x, |w s x| ≤ M)
    (hwf : ∀ s, 0 < s → s ≤ T → ∀ x, c ≤ w s x)
    (huc : HasContinuousSlices T u) (hwc : HasContinuousSlices T w)
    (hum : HasJointMeasurability u) (hwm : HasJointMeasurability w)
    (hd : ∀ s, 0 < s → s ≤ T → ∀ x, |u s x - w s x| ≤ d)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (x : intervalDomainPoint) :
    |intervalConjugateDuhamelMapM p u₀ u t x -
        intervalConjugateDuhamelMapM p u₀ w t x| ≤
      (|p.χ₀| * (heatGradientLinftyLinftyConstant * (2 * Real.sqrt T) *
          chemFluxMLipschitzConstant p c M) + T * CL) * d := by sorry
