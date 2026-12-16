-- Prove2me | Theorems.hex_65.hex_56.Thm_Chemotaxis_Paper2_Lemma_2_6_intervalDomain_concrete_terminal
-- name    : Chemotaxis.Paper2.Lemma_2_6_intervalDomain_concrete_terminal
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:57.700022+00:00
-- url     : https://prove2.me/theorems/65568b8c-5395-5f1a-ac11-d62f6eb153c2
-- title:
--   Conditional $L^p$ power bounds on terminal time windows for the Neumann chemotaxis system on the unit interval
-- statement:
--   Let $T>0$ be a finite terminal time, let $t\in(0,T)$ denote time, and let $x\in[0,1]$ denote position. Let $u$ be the population density and $v$ the chemical concentration of a classical solution, with $u(t,x)>0$ and $v(t,x)\ge 0$ throughout $(0,T)\times[0,1]$. The spatial slices of both fields are $C^2$ on $(0,1)$, and their time slices at each $x\in[0,1]$ are $C^1$ on $(0,T)$. The classical regularity includes joint continuity of the time derivative of $u$ on $(0,T)\times(0,1)$. In the spatial interior the equations are
--   $$
--   \begin{aligned}
--   u_t &= u_{xx}-\chi_0\partial_x\!\left(\frac{u\,v_x}{(1+v)^\beta}\right)+u(a-bu^\alpha), \\
--   0 &= v_{xx}-\mu v+\nu u^\gamma.
--   \end{aligned}
--   $$
--   Subscripts and $\partial_x$ denote partial derivatives. At both endpoints the one-sided spatial derivatives of $u$ and $v$ from within the interval vanish for every $t\in(0,T)$, giving homogeneous Neumann boundary conditions. The real parameters $a,b\ge 0$ govern growth and damping, $\alpha>0$ is the damping exponent, $\mu>0$ is the chemical removal rate, $\nu>0$ is the chemical production coefficient, and $\gamma>0$ is the production exponent. The chemotactic flux is scaled by $\chi_0\in\mathbb R$ and attenuated by the denominator exponent $\beta\ge 0$. The parameter set also contains a positive integer $N$, which enters the bootstrap threshold without being required to equal the spatial dimension of the interval, and a positive real parameter $m$, which does not enter the displayed equations or estimates.
--
--   The result is conditional on a starting power bound and an energy inequality. Let $\rho>0$ be the exponent increment and let $p_0$ be a real starting exponent with $p_0>\max\{1,\rho N/2\}$. Assume there is a constant $C_0\in\mathbb R$ such that $\int_0^1 u(t,x)^{p_0}\,dx\le C_0$ for every $0<t<T$. Assume also that for each real exponent $q\ge p_0$ there exist constants $A,B,K>0$ and $L\in\mathbb R$, independent of time but allowed to depend on $q$, such that for every $0<t<T$,
--   $$
--   \frac{1}{q}\frac{d}{dt}\int_0^1 u(t,x)^q\,dx
--   +A\int_0^1\left|\partial_x\bigl(u(t,x)^{q/2}\bigr)\right|^2\,dx
--   +B\int_0^1 u(t,x)^q\,dx
--   \le K\int_0^1 u(t,x)^{q+\rho}\,dx+L.
--   $$
--   Here $A$ and $B$ weight the spatial derivative term and the power integral on the left, $K$ weights the higher power integral on the right, and $L$ is an additive constant. All integrals are with respect to spatial length, and $d/dt$ differentiates the power integral in time.
--
--   Under these assumptions, for each real exponent $p>1$ and each anchor time $s$ with $0<s<T$, there exists a finite real constant $C$ such that
--   $$
--   \int_0^1 u(t,x)^p\,dx\le C\qquad\text{for every }s\le t<T.
--   $$
--   The constant $C$ can depend on $p$ and $s$ but is independent of $t$ on that window.
--
--   The result upgrades control at a single exponent to control at every finite exponent above one on each window $[s,T)$. It does not assert that the bounds are uniform as the anchor time tends to zero.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Lemma 2.6, PDF p. 20.
-- source:
--   Chemotaxis/Paper2/IntervalDomainLem26ConcreteTerminal.lean, lines 59-70, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_47.hex_9f.Def_Chemotaxis_PDE_Interval_MoserAgmonInequality
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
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
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.IntervalDomainExistence.MoserAgmonInequality
open Chemotaxis

theorem Chemotaxis.Paper2.Lemma_2_6_intervalDomain_concrete_terminal
    {params : CM2Params} {T rho p0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain params T u v)
    (hboot : AbstractLpBootstrapHypothesis intervalDomain u
      (params.N : ℝ) T rho p0)
    (henergy : LpBootstrapEnergyInequality intervalDomain u T rho p0) :
    ∀ pExp > 1, LpPowerBoundedOnTerminalWindow intervalDomain pExp T u := by sorry
