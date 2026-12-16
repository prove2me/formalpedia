-- Prove2me | Theorems.hex_be.hex_e3.Thm_Chemotaxis_Paper2_intervalDomain_Proposition_2_2
-- name    : Chemotaxis.Paper2.intervalDomain_Proposition_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.251179+00:00
-- url     : https://prove2.me/theorems/bee3d6f0-f857-5cdb-bca8-82079684da57
-- title:
--   Conditional weighted gradient estimates for the chemical concentration on the unit interval
-- statement:
--   Let $N$ be a positive integer and let $\alpha,\gamma,m,\mu,\nu$ be positive real parameters. Let $a,b,\beta$ be nonnegative real parameters and let $\chi_0$ be an arbitrary real parameter. The spatial domain is the unit interval $[0,1]$ regardless of $N$, and neither $N$ nor $m$ enters the equations or estimates below.
--
--   For every $T>0$, the estimates are conditional on the real-valued functions $u(t,x)$ and $v(t,x)$, representing the population density and chemical concentration at time $t$ and position $x$, forming a classical solution on the time interval $(0,T)$. For each $t\in(0,T)$, both functions are twice continuously differentiable in $x$ on $(0,1)$. For each $x\in[0,1]$, both are continuously differentiable in time on $(0,T)$, and $u_t$ is jointly continuous on $(0,T)\times(0,1)$. At every such time, $u>0$ and $v\ge 0$ throughout $[0,1]$. On $(0,T)\times(0,1)$ the equations are
--   $$
--   \begin{aligned}
--   u_t &= u_{xx}-\chi_0\,\partial_x\!\left(\frac{u v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Subscripts denote partial derivatives. The coefficient $\chi_0$ multiplies the chemotactic flux, $\beta$ is its sensitivity decay exponent, $a$ is the linear growth coefficient, and $b$ and $\alpha$ determine the damping term. The chemical removal rate is $\mu$, the production coefficient is $\nu$, and the production exponent is $\gamma$. At every $t\in(0,T)$, homogeneous Neumann conditions require the right spatial derivatives of both functions at $0$ and the left spatial derivatives of both functions at $1$ to vanish. No initial condition is imposed.
--
--   For every such solution and every real exponent $q>1$, there exists a constant $M>0$ such that both inequalities below hold for every $t\in(0,T)$. The integrals are with respect to the spatial variable $x$, and $|v_x|$ is the magnitude of the spatial derivative.
--
--   1. The estimate with weight determined by $v$ is
--   $$
--   \int_0^1 \frac{|v_x(t,x)|^{2q}}{v(t,x)^q}\,dx
--   \le M\int_0^1 u(t,x)^{\gamma q}\,dx.
--   $$
--   The quotient in this integral is taken to be zero where $v(t,x)=0$.
--
--   2. The estimate with weight determined by $1+v$ is
--   $$
--   \int_0^1 \frac{|v_x(t,x)|^{2q}}{(1+v(t,x))^{(1+\beta)q}}\,dx
--   \le \bigl[\beta^\beta(1+\beta)^{-(1+\beta)}\bigr]^q M\int_0^1 u(t,x)^{\gamma q}\,dx.
--   $$
--   The factor in square brackets is $1$ when $\beta=0$.
--
--   The result bounds two weighted spatial gradient integrals of the chemical concentration by the spatial integral of $u^{\gamma q}$ at the same time. A single constant $M$, chosen before the time $t$, serves in both bounds throughout $(0,T)$.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 2.2, PDF p. 23.
-- source:
--   Chemotaxis/Paper2/IntervalDomainWeightedGradientEstimate.lean, lines 786-790, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.intervalDomain_Proposition_2_2 (p : CM2Params) :
    Proposition_2_2 intervalDomain p := by sorry
