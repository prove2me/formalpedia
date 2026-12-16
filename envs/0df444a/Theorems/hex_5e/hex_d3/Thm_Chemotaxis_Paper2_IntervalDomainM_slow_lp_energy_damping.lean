-- Prove2me | Theorems.hex_5e.hex_d3.Thm_Chemotaxis_Paper2_IntervalDomainM_slow_lp_energy_damping
-- name    : Chemotaxis.Paper2.IntervalDomainM.slow_lp_energy_damping
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:15:01.006419+00:00
-- url     : https://prove2.me/theorems/5ed35b9f-da9d-58d8-b7f4-f0e945fc981a
-- title:
--   Conditional $L^q$ energy damping before a prescribed time
-- statement:
--   Let $T>0$ be a real time horizon, and let $u$ and $v$ be a classical population density and chemical concentration on $[0,1]$ for $0<t<T$. For every such $t$, assume $u(t,x)>0$ and $v(t,x)\ge 0$ on the closed interval. In the interior $0<x<1$ they satisfy $u_t=u_{xx}-\chi_0\partial_x\bigl(u^m v_x/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both $u_x$ and $v_x$ vanish at both endpoints for every $0<t<T$. Subscripts denote partial derivatives in time $t$ or position $x$. The chemotactic strength $\chi_0$ is real and unrestricted in sign. The real exponents $\alpha>0$ and $\gamma>0$ govern population damping and chemical production, respectively. The real rates $\mu>0$ and $\nu>0$ govern chemical decay and production, while $a\ge 0$ and $b\ge 0$ are the real population growth and damping coefficients. The parameter set includes a positive integer $N$ that does not enter the equations or the estimate. This conditional result requires $a=0$ or $b>0$, a density exponent $0<m<1$, and a sensitivity exponent $\beta\ge 1$. For a nonnegative integer $k$ counting the descent steps, take the real energy exponent $q=2^{k+1}(1-m)>1$.
--
--   Let the initial density $u_0$ be real-valued, bounded, and continuous on $[0,1]$ and strictly positive on $(0,1)$. Assume that $u$ has uniform initial trace $u_0$. That is, for every $\varepsilon>0$ there exists $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ for every $0<t<\delta$.
--
--   Define the $L^q$ energy by $E_q(t)=\int_0^1 |u(t,x)|^q\,dx$. There exists a real constant $K\ge 0$ such that for every $0<t<T$,
--   $$
--   \frac{1}{q}\frac{d}{dt}E_q(t)+E_q(t)\le K.
--   $$
--
--   The inequality places the energy and its scaled time derivative under a single time-independent upper bound throughout $(0,T)$, with the energy itself appearing as a damping term.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMSlowLpBound.lean, lines 327-454, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper2.IntervalDomainM.slow_lp_energy_damping
    {p : CM2Params} {T pExp : ℝ} {steps : ℕ}
    {u₀ : intervalDomain.Point → ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hguard : p.a = 0 ∨ 0 < p.b)
    (hu₀ : PositiveInitialDatum intervalDomainM u₀)
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1)
    (hpdef : pExp = (2 : ℝ) ^ (steps + 1) * (1 - p.m))
    (hp : 1 < pExp) :
    ∃ K, 0 ≤ K ∧ ∀ t, 0 < t → t < T →
      (1 / pExp) * deriv (fun τ => intervalDomainLpEnergy pExp u τ) t +
        intervalDomainLpEnergy pExp u t ≤ K := by sorry
