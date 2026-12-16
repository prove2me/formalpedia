-- Prove2me | Theorems.hex_75.hex_b9.Thm_Chemotaxis_Paper2_IntervalDomainM_critical_lp_energy_damping_global
-- name    : Chemotaxis.Paper2.IntervalDomainM.critical_lp_energy_damping_global
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:55.922702+00:00
-- url     : https://prove2.me/theorems/75b9db1a-8917-54ec-855a-c933d4d4bbe3
-- title:
--   Conditional global differential damping of the density energy
-- statement:
--   Let $u$ and $v$ be a global classical population density and chemical concentration on $[0,1]$, so that the classical solution conditions hold on $(0,T)$ for every real $T>0$. At every positive time $t$, one has $u(t,x)>0$ and $v(t,x)\ge 0$ for all $x\in[0,1]$. On $0<x<1$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m(1+v)^{-\beta}v_x\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$, with $u_x=v_x=0$ at both endpoints at every positive time. Subscripts and $\partial_x$ denote the indicated classical time or spatial derivatives. The real parameters are the flux exponent $m>0$, the sensitivity decay exponent $\beta\ge 0$, the chemotactic strength $\chi_0$, the growth and damping coefficients $a,b\ge 0$, the reaction exponent $\alpha>0$, the chemical decay and production coefficients $\mu,\nu>0$, and the production exponent $\gamma>0$. The parameter set also includes a positive integer $N$, which does not enter the interval equations or the estimate.
--
--   Let the initial density $u_0$ be bounded and continuous on $[0,1]$ and strictly positive on $(0,1)$. Assume that for every tolerance $\varepsilon>0$ there is a $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ whenever $0<t<\delta$. The estimate is conditional on $a=0$ or $b>0$, on $\beta\ge 1$ and $m=1$, and on the strict sensitivity restriction $0<\chi_0<(2\beta-1)/r$ for a real energy exponent $r>1$. Define $Y(t)=\int_0^1|u(t,x)|^r\,dx$, where vertical bars denote absolute value and $dx$ denotes integration in space. There exists a real constant $K\ge 0$ such that
--   $$
--   \frac{1}{r}Y'(t)+Y(t)\le K\qquad\text{for every }t>0,
--   $$
--   where $Y'(t)$ is the time derivative of the density energy.
--
--   The estimate gives a scalar differential inequality with unit damping on the density energy and a single upper bound on its right-hand side for all positive times.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalGlobalLpSeed.lean, lines 25-211, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper2.IntervalDomainM.critical_lp_energy_damping_global
    {p : CM2Params} {pExp : ℝ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm : p.m = 1)
    (hchi : 0 < p.χ₀) (hp : 1 < pExp)
    (hupper : p.χ₀ < (2 * p.β - 1) / pExp) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpEnergy pExp u t ≤ K := by sorry
