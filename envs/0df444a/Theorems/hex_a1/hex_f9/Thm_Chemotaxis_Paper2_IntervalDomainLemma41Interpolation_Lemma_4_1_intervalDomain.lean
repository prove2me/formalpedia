-- Prove2me | Theorems.hex_a1.hex_f9.Thm_Chemotaxis_Paper2_IntervalDomainLemma41Interpolation_Lemma_4_1_intervalDomain
-- name    : Chemotaxis.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:52.86956+00:00
-- url     : https://prove2.me/theorems/a1f9e713-e081-56e4-8da2-2c9502985e66
-- title:
--   Mass and gradient interpolation for positive Neumann chemotaxis solutions on the unit interval
-- statement:
--   Fix a positive integer $N$ and real parameters $\alpha,\gamma,m,\mu,\nu>0$, $a,b,\beta\ge 0$, and $\chi_0\in\mathbb R$. The spatial domain is the closed unit interval $[0,1]$ of length one, with interior $(0,1)$ and boundary $\{0,1\}$. The parameter $N$ does not determine the dimension of this fixed interval, and $m$ does not enter the equations or the estimate. The parameters $a$ and $b$ are the growth and damping coefficients, $\alpha$ is the exponent in the damping factor, $\mu$ is the chemical decay coefficient, $\nu$ is the chemical production coefficient, $\gamma$ is the production exponent, $\chi_0$ is the chemotactic coupling coefficient, and $\beta$ is the exponent in the denominator of the chemotactic flux.
--
--   For every bounded continuous initial density $u_0$ on $[0,1]$ with $u_0(x)>0$ for every $x\in(0,1)$, every real $T>0$, and every pair of real-valued functions $u$ and $v$ of real time $t$ and position $x\in[0,1]$ satisfying the following solution and trace hypotheses, the estimate below holds. The population density $u$ is strictly positive and the chemical concentration $v$ is nonnegative on $(0,T)\times[0,1]$. At each $t\in(0,T)$ both spatial profiles are twice continuously differentiable on $(0,1)$. At each $x\in[0,1]$ both time profiles are continuously differentiable on $(0,T)$, and their time derivatives are jointly continuous on $(0,T)\times(0,1)$. On $(0,T)\times(0,1)$ the equations are $u_t=u_{xx}-\chi_0\partial_x\bigl(u v_x/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Subscripts denote partial derivatives, and $\partial_x$ denotes differentiation in space. At every $t\in(0,T)$ both spatial profiles satisfy homogeneous Neumann conditions at both endpoints, meaning that the right derivatives at $0$ and the left derivatives at $1$ vanish. The initial trace is uniform on $[0,1]$, meaning that for every real tolerance $\eta>0$ there is a real $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\eta$ whenever $0<t<\delta$.
--
--   For every real $\varepsilon>0$ and every real exponent $q>1$, there exists a real constant $C_\varepsilon>0$ such that for every $t\in(0,T)$,
--   $$
--   \int_0^1 u(t,x)^q\,dx
--   \le \varepsilon\int_0^1 u(t,x)^{q-2}|u_x(t,x)|^2\,dx
--   + C_\varepsilon\left(\int_0^1 u(t,x)\,dx\right)^q.
--   $$
--   Here $dx$ denotes integration with respect to length on the interval, and $|u_x|$ is the magnitude of the spatial derivative of the density. The constant is chosen after the data, solution, and exponents are fixed and before the time $t$ is quantified.
--
--   The estimate controls the $q$th power of the spatial $L^q$ norm of the density by its weighted gradient energy with an arbitrarily small positive coefficient and by the $q$th power of its mass at the same time. A single choice of the mass coefficient works throughout the open time interval.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Lemma 4.1, PDF p. 32.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLemma41InterpolationEstimates.lean, lines 42-46, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainLemma41Interpolation.Lemma_4_1_intervalDomain (p : CM2Params) :
    Lemma_4_1 intervalDomain p := by sorry
