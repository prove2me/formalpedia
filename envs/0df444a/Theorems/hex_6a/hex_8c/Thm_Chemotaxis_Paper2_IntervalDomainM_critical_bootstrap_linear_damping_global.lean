-- Prove2me | Theorems.hex_6a.hex_8c.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_bootstrap_linear_damping_global
-- name    : Chemotaxis.Paper2.IntervalDomainM.critical_bootstrap_linear_damping_global
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:58.134538+00:00
-- url     : https://prove2.me/theorems/6a8cd5a9-1830-57cc-b9bc-bed301e787ec
-- title:
--   Conditional linear damping inequality for higher density moments in the critical regime
-- statement:
--   Let $u$ and $v$ be a global classical cell density and chemical concentration on $[0,1]$. For every positive time they satisfy $u>0$ and $v\ge 0$ on the closed interval, and $u_x=v_x=0$ at both endpoints. In the interior the equations are $u_t=u_{xx}-\chi_0\partial_x(u^m v_x/(1+v)^\beta)+u(A-Bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, where subscripts denote partial derivatives in time $t$ or position $x$. Here $m=1$ is the critical flux exponent and $\beta\ge 1$ is the sensitivity exponent. The remaining coefficients are the real chemotactic coefficient $\chi_0$, the logistic growth and damping coefficients $A,B\ge 0$, the logistic exponent $\alpha>0$, the chemical decay rate $\mu>0$, the production coefficient $\nu>0$, and the production exponent $\gamma>0$.
--
--   Fix a real seed exponent $P_0>\max\{1,\gamma N/2\}$, where $N$ is the positive integer dimension parameter of the model. The conclusion is conditional on a real constant $C_0$ with $\int_0^1 u(t,x)^{P_0}\,dx\le C_0$ for every $t>0$. For any fixed real exponent $P\ge P_0$, define the density energy $E_P(t)=\int_0^1 |u(t,x)|^P\,dx$, with integration against Lebesgue measure. There exists a real constant $D$, independent of time, such that
--
--   $$
--   \frac{1}{P}\frac{d}{dt}E_P(t)+E_P(t)\le D\qquad\text{for every }t>0.
--   $$
--
--   The inequality supplies a time-uniform upper bound for the sum of the scaled energy derivative and the linearly damped energy at each fixed exponent $P\ge P_0$. It assumes global classical solvability rather than establishing it.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalGlobalLpBootstrap.lean, lines 345-492, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Definitions.hex_ef.hex_8a.Def_Chemotaxis_Paper2_IntervalDomainEnergyStep
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.critical_bootstrap_linear_damping_global
    {p : CM2Params} {p0 pExp C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (hm : p.m = 1) (hbeta : 1 ≤ p.β)
    (hp0 : max 1 (p.γ * (p.N : ℝ) / 2) < p0)
    (hseed : ∀ t, 0 < t →
      intervalDomainM.integral (fun x => (u t x) ^ p0) ≤ C0)
    (hpExp : p0 ≤ pExp) :
    ∃ D, ∀ t, 0 < t →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpEnergy pExp u t ≤ D := by sorry
