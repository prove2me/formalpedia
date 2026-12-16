-- Prove2me | Theorems.hex_4f.hex_b7.Thm_Chemotaxis_Paper2_intervalDomain_Paper2MassComparisonPrinciple
-- name    : Chemotaxis.Paper2.intervalDomain_Paper2MassComparisonPrinciple
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:37.392017+00:00
-- url     : https://prove2.me/theorems/4fb78d5e-0d5d-51d9-a0de-6734f914a7cf
-- title:
--   Conditional mass conservation and logistic upper bound on the unit interval
-- statement:
--   Fix an arbitrary parameter set with a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$, where $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge 0$, and $\chi_0$ has no sign restriction. Here $a$ is the linear growth rate, $b$ is the damping coefficient, $\alpha$ is the damping exponent, $\gamma$ is the chemical production exponent, $\mu$ is the chemical decay rate, $\nu$ is the chemical production coefficient, $\chi_0$ is the chemotactic coefficient, and $\beta$ is the sensitivity exponent. The dimension parameter $N$ and the positive model parameter $m$ do not enter the interval equations or the mass comparison.
--
--   For every bounded continuous real initial density $u_0$ on $[0,1]$ with $u_0(x)>0$ for every $x\in(0,1)$, take any real $T>0$ and any real-valued density $u$ and chemical concentration $v$ defined for all real times and all $x\in[0,1]$. Assume that for every $0<t<T$, both spatial profiles are twice continuously differentiable on $(0,1)$, and that $u(t,x)>0$ and $v(t,x)\ge 0$ for every $x\in[0,1]$. At each fixed $x\in[0,1]$, both time profiles are continuously differentiable on $(0,T)$, and their time derivatives are jointly continuous on $(0,T)\times(0,1)$. Assume that for every $0<t<T$ and $0<x<1$ the parabolic–elliptic system is satisfied
--
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_{xx}u-\chi_0\partial_x\!\left(\frac{u\,\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--
--   Here $t$ is time, $x$ is position, and $\partial_t$, $\partial_x$, and $\partial_{xx}$ denote the first time derivative and the first and second spatial derivatives. For every $0<t<T$, the homogeneous Neumann conditions require the right-hand spatial derivatives of both profiles at $0$ and the left-hand spatial derivatives of both profiles at $1$ to vanish. Assume the uniform initial trace on the closed interval, meaning that for every $\varepsilon>0$ there exists $\delta>0$ such that every $t$ with $0<t<\delta$ satisfies $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$.
--
--   Define the total mass by $M(t)=\int_0^1 u(t,x)\,dx$ and the initial mass by $M_0=\int_0^1 u_0(x)\,dx$, with $dx$ denoting integration in the spatial variable. The comparison is conditional on the exact mass derivative identity at every $0<t<T$
--
--   $$
--   M'(t)=\int_0^1 u(t,x)\bigl(a-bu(t,x)^\alpha\bigr)\,dx.
--   $$
--
--   Under these hypotheses the following conditional conclusions hold.
--
--   1. If $a=0$ and $b=0$, then for every $0<t<T$
--
--   $$
--   M(t)=M_0.
--   $$
--
--   2. If $a>0$ and $b>0$, then for every $0<t<T$
--
--   $$
--   M(t)\le \max\left\{M_0,\left(\frac{a}{b}\right)^{1/\alpha}\right\}.
--   $$
--
--   The second entry in the maximum is the positive logistic equilibrium density multiplied by the length of the interval, which is one.
--
--   The result is the scalar mass comparison step. It uses the uniform initial trace to identify the limiting initial mass and takes the exact mass derivative identity as a hypothesis. Its conclusions concern only the total mass at strictly positive times before $T$ in the two stated coefficient regimes.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMass.lean, lines 737-887, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper2.intervalDomain_Paper2MassComparisonPrinciple
    (p : CM2Params) :
    Paper2MassComparisonPrinciple intervalDomain p := by sorry
