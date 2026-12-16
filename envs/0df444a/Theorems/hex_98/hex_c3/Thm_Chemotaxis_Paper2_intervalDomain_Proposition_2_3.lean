-- Prove2me | Theorems.hex_98.hex_c3.Thm_Chemotaxis_Paper2_intervalDomain_Proposition_2_3
-- name    : Chemotaxis.Paper2.intervalDomain_Proposition_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:33.676734+00:00
-- url     : https://prove2.me/theorems/98c38adf-765a-5cee-bf9a-99806a13cecf
-- title:
--   Conditional weighted signal estimate for the Neumann chemotaxis system on the unit interval
-- statement:
--   Fix a positive integer $N$ and real model parameters $\alpha,\gamma,m,\mu,\nu,\chi_0,a,b,\beta$ with $\alpha,\gamma,m,\mu,\nu>0$ and $a,b,\beta\ge 0$. No sign condition is imposed on $\chi_0$. The parameters $N$ and $m$ do not enter the equations or the estimate below, and the spatial domain is the unit interval $[0,1]$.
--
--   For every $T>0$, the estimate is conditional on the real-valued population density $u$ and signal concentration $v$, defined on $\mathbb{R}\times[0,1]$, being a classical solution on the time interval $(0,T)$. For every time $t\in(0,T)$ and spatial point $x\in[0,1]$, require $u(t,x)>0$ and $v(t,x)\ge 0$. At each such time, both spatial profiles are twice continuously differentiable on $(0,1)$. At each $x\in[0,1]$, both time profiles are continuously differentiable on $(0,T)$, and their time derivatives are jointly continuous on $(0,T)\times(0,1)$. In the interior $(0,T)\times(0,1)$ the equations are $\partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u\partial_xv/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Here $\partial_t$ denotes the time derivative and $\partial_x$ and $\partial_{xx}$ denote the first and second spatial derivatives. The coefficient $\chi_0$ scales the chemotactic flux and $\beta$ governs its signal dependence. The coefficients $a$ and $b$ govern population growth and damping, respectively, and $\alpha$ is the damping exponent. The coefficients $\mu$ and $\nu$ govern signal decay and production, respectively, and $\gamma$ is the production exponent. At every $t\in(0,T)$, both functions satisfy homogeneous Neumann conditions, meaning that their right-hand spatial derivatives at $0$ and left-hand spatial derivatives at $1$ exist and vanish.
--
--   For each such solution, for every real exponent $q>\max\{1,\beta\}$ and every $\varepsilon>0$, there exists a constant $C_\varepsilon>0$ such that for every $t\in(0,T)$,
--   $$
--   \int_0^1 \frac{v(t,x)^{q+1}}{(1+v(t,x))^\beta}\,dx
--   \le
--   \varepsilon\int_0^1 \frac{u(t,x)^{\gamma(q+1)}}{(1+v(t,x))^\beta}\,dx
--   +
--   C_\varepsilon\left(\int_0^1 \frac{v(t,x)}{(1+v(t,x))^{\beta/(q+1)}}\,dx\right)^{q+1}.
--   $$
--   All integrals are with respect to the spatial variable $x$ on $[0,1]$. The coefficient $\varepsilon$ is prescribed before $C_\varepsilon$ is chosen, and the same $C_\varepsilon$ applies at every time in $(0,T)$.
--
--   The estimate bounds the spatial moment of order $q+1$ of the weighted signal $v/(1+v)^{\beta/(q+1)}$ by the weighted moment of the source profile $u^\gamma$ with an arbitrarily small positive coefficient, plus the $(q+1)$st power of the spatial integral of the weighted signal.
--
--   See also Chen–Ruau–Shen I (arXiv 2512.14858v1), Proposition 2.3, PDF p. 24.
-- source:
--   Chemotaxis/Paper2/IntervalDomainProposition23.lean, lines 885-976, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

theorem Chemotaxis.Paper2.intervalDomain_Proposition_2_3 (p : CM2Params) :
    Proposition_2_3 intervalDomain p := by sorry
