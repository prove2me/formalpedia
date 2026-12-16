-- Prove2me | Theorems.hex_92.hex_89.Thm_Chemotaxis_Paper2_IntervalDomainMRestartedLpLinfGeneral_Proposition_2_5_intervalDomainM_of_restarted_affine_general
-- name    : Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.Proposition_2_5_intervalDomainM_of_restarted_affine_general
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.286624+00:00
-- url     : https://prove2.me/theorems/92893175-2a57-58e4-9d66-9d8372d0e375
-- title:
--   Conditional uniform boundedness from an integral power bound for nonlinear chemotaxis on the unit interval
-- statement:
--   Fix a positive integer $N$, positive real parameters $\alpha,\gamma,m,\mu,\nu$, nonnegative real parameters $a,b,\beta$, and an unrestricted real chemotactic coefficient $\chi_0$. The spatial domain is the unit interval $[0,1]$, with interior $(0,1)$ and boundary $\{0,1\}$. The integer $N$ enters the exponent threshold and is not required to equal the spatial dimension of the interval.
--
--   For every bounded continuous real-valued initial density $u_0$ on $[0,1]$ with $u_0(x)>0$ for every $x\in(0,1)$, every real $T>0$, and every pair of real-valued fields $u$ and $v$ on $\mathbb R\times[0,1]$, assume the following classical solution and initial trace conditions. The cell density $u(t,x)$ is strictly positive and the chemical concentration $v(t,x)$ is nonnegative for every $0<t<T$ and every $x\in[0,1]$. At each such time both spatial profiles are twice continuously differentiable on $(0,1)$. At each $x\in[0,1]$ both time profiles are continuously differentiable on $(0,T)$, and the time derivative of $u$ is jointly continuous on $(0,T)\times(0,1)$. For $0<t<T$ and $0<x<1$ the fields satisfy
--   $$
--   \begin{aligned}
--   \partial_t u &= \partial_{xx}u-\chi_0\partial_x\!\left(\frac{u^m\partial_x v}{(1+v)^\beta}\right)+u(a-bu^\alpha),\\
--   0 &= \partial_{xx}v-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Here $t$ is time and $x$ is position. The operators $\partial_t$, $\partial_x$, and $\partial_{xx}$ denote the first time derivative and the first and second spatial derivatives, respectively. The exponent $m$ governs the density dependence of the chemotactic flux and $\beta$ governs its attenuation by the chemical concentration. The coefficients $a$ and $b$ govern linear growth and nonlinear damping, with $\alpha$ determining the density dependence of the damping. The coefficient $\mu$ is the chemical decay rate, and $\nu$ and $\gamma$ are the coefficient and density exponent of chemical production. For every $0<t<T$, both fields satisfy homogeneous Neumann conditions, meaning that their right spatial derivatives at $0$ and their left spatial derivatives at $1$ vanish. The initial trace is uniform on $[0,1]$, meaning that for every real $\varepsilon>0$ there exists a real $\delta>0$ such that $\sup_{x\in[0,1]}|u(t,x)-u_0(x)|<\varepsilon$ for every $0<t<\delta$.
--
--   For every real exponent $q$ satisfying $\max\{N,mN,\gamma N\}<q$, the conclusion is conditional on a uniform bound for the spatial integral of $u^q$. Precisely,
--   $$
--   \left(\exists C\in\mathbb R\ \forall t\in(0,T)\quad \int_0^1 u(t,x)^q\,dx\le C\right)
--   \Longrightarrow
--   \left(\exists M\in\mathbb R\ \forall t\in(0,T)\quad \sup_{x\in[0,1]}|u(t,x)|\le M\right).
--   $$
--   Here $C$ bounds the integral over the unit interval with respect to length, and $M$ bounds the spatial supremum of the absolute density. Each bound is independent of time on $(0,T)$.
--
--   The result upgrades a uniform integral power bound at any exponent strictly above the stated threshold to a uniform spatial supremum bound for the cell density over the same open time interval, with the spatial bound including both Neumann endpoints.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 2.5, PDF p. 26.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMRestartedLpLinfGeneral.lean, lines 496-528, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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

theorem Chemotaxis.Paper2.IntervalDomainMRestartedLpLinfGeneral.Proposition_2_5_intervalDomainM_of_restarted_affine_general
    (p : CM2Params) : Proposition_2_5 intervalDomainM p := by sorry
