-- Prove2me | Theorems.hex_7d.hex_68.Thm_Chemotaxis_Paper2_intervalDomain_Proposition_2_4
-- name    : Chemotaxis.Paper2.intervalDomain_Proposition_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:37.366355+00:00
-- url     : https://prove2.me/theorems/7d684026-6f2a-59ba-8ac0-681a691249a1
-- title:
--   Conditional mass conservation and logistic mass bounds on the Neumann unit interval
-- statement:
--   Fix a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$ with $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\geq 0$. There is no sign restriction on the chemotactic coefficient $\chi_0$. The spatial domain is the unit interval $[0,1]$, of length one, independently of $N$. Neither $N$ nor $m$ enters the equations or the mass formulas below.
--
--   For every bounded continuous initial density $u_0$ on $[0,1]$ that is strictly positive on $(0,1)$, every real $T>0$, and every pair of real-valued functions $u$ and $v$ of real time $t$ and position $x\in[0,1]$, assume that $u$ and $v$ form a classical solution on $(0,T)$ with the initial trace specified below. The density $u$ is strictly positive and the chemical concentration $v$ is nonnegative for every $0<t<T$ and every $x\in[0,1]$. For each such time, both spatial profiles are twice continuously differentiable on $(0,1)$. For each $x\in[0,1]$, both time profiles are continuously differentiable on $(0,T)$, and the time derivative field of $u$ is jointly continuous on $(0,T)\times(0,1)$. At each endpoint, the right-hand spatial derivatives at $0$ and the left-hand spatial derivatives at $1$ vanish for both profiles at every $0<t<T$. On $(0,T)\times(0,1)$ the equations are
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_{xx}u-\chi_0\,\partial_x\!\left(\frac{u\,\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Here $\partial_t$ denotes the time derivative, and $\partial_x$ and $\partial_{xx}$ denote the first and second spatial derivatives. The coefficients $a$ and $b$ govern linear growth and nonlinear damping, respectively, with damping exponent $\alpha$. The coefficient $\mu$ governs chemical decay, while $\nu$ and $\gamma$ set the coefficient and exponent of chemical production. The exponent $\beta$ governs the dependence of the chemotactic flux on $v$. The initial trace is uniform in space. For every tolerance $\varepsilon>0$ there is a time threshold $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ for every $0<t<\delta$.
--
--   Let $M(t)=\int_0^1 u(t,x)\,dx$ be the total density at time $t$, and let $M_0=\int_0^1 u_0(x)\,dx$ be the initial mass, with integration taken with respect to spatial length. The two conditional conclusions are
--
--   1. If $a=b=0$, the mass equals its initial value at every $0<t<T$.
--   2. If $a>0$ and $b>0$, the mass at every $0<t<T$ is bounded above by the larger of its initial value and $(a/b)^{1/\alpha}$.
--
--   $$
--   \begin{aligned}
--   a=b=0 &\implies M(t)=M_0 \quad\text{for every }0<t<T,\\
--   a>0\ \text{and}\ b>0 &\implies M(t)\leq\max\!\left\{M_0,(a/b)^{1/\alpha}\right\}\quad\text{for every }0<t<T.
--   \end{aligned}
--   $$
--
--   The result controls the spatial integral of the density throughout the open solution time interval. It gives exact conservation in the absence of growth and damping, and a time-independent upper bound when both are present. Neither conditional conclusion applies when exactly one of $a$ and $b$ vanishes.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 2.4, PDF p. 26.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMass.lean, lines 889-894, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology
open Chemotaxis

theorem Chemotaxis.Paper2.intervalDomain_Proposition_2_4
    (p : CM2Params) :
    Proposition_2_4 intervalDomain p := by sorry
