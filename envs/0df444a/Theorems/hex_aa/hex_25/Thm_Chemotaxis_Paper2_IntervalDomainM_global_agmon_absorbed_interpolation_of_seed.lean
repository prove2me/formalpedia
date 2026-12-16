-- Prove2me | Theorems.hex_aa.hex_25.Thm_Chemotaxis_Paper2_IntervalDomainM_global_agmon_absorbed_interpolation_of_seed
-- name    : Chemotaxis.Paper2.IntervalDomainM.global_agmon_absorbed_interpolation_of_seed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:34.319031+00:00
-- url     : https://prove2.me/theorems/aa25e7c0-0a99-5faf-9d73-e474bc672f27
-- title:
--   Conditional interpolation estimate from a uniform density moment
-- statement:
--   Let $u$ be the population density and $v$ the chemical concentration on the unit interval $[0,1]$. Assume a classical parabolic–elliptic solution on $(0,T)$ for every real $T>0$, with $u(t,x)>0$ and $v(t,x)\ge 0$ on the entire closed interval at every positive time $t$. Both fields have zero outward normal derivative at the endpoints. At interior positions $0<x<1$ they satisfy $\partial_t u=\partial_{xx}u-\chi_0\partial_x\bigl(u(1+v)^{-\beta}\partial_x v\bigr)+u(a-bu^\alpha)$ and $0=\partial_{xx}v-\mu v+\nu u^\gamma$. Here $x$ is position, $\partial_t$ denotes time differentiation, and $\partial_x$ and $\partial_{xx}$ denote first and second spatial differentiation. The real coefficient $\chi_0$ scales the chemotactic flux, which is linear in its density factor, and $\beta\ge 0$ is the sensitivity exponent. The constants $a,b\ge 0$ are the growth and damping coefficients, and $\alpha>0$ is the damping exponent. The constants $\mu,\nu>0$ are the chemical decay and production coefficients, and $\gamma>0$ is the production exponent. The parameter set includes a positive integer $N$ used in the exponent threshold and a positive real density exponent $m$ that does not enter this specialization.
--
--   This estimate is conditional on the following uniform moment bound. Let $\rho>0$ be a real exponent increment, let $r_0$ be a real exponent with $r_0>\max\{1,\rho N/2\}$, and let $A$ be a real constant such that $\int_0^1 u(t,x)^{r_0}\,dx\le A$ for every $t>0$. For every real exponent $r\ge r_0$ and every real $\varepsilon>0$, there exists a real constant $C_\varepsilon$ such that for every $t>0$,
--   $$
--   \int_0^1 u(t,x)^{r+\rho}\,dx \le \varepsilon\int_0^1 \bigl|\partial_x(u(t,x)^{r/2})\bigr|^2\,dx+C_\varepsilon.
--   $$
--   Here $|\cdot|$ is absolute value and $dx$ denotes spatial integration. The constant $C_\varepsilon$ may depend on the chosen exponent and coefficient but is independent of $t$.
--
--   The estimate controls the density moment of order $r+\rho$ by the spatial gradient energy of the density raised to the power $r/2$, with an arbitrarily small positive energy coefficient and a time-independent remainder.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMCriticalGlobalLpBootstrap.lean, lines 38-239, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis

theorem Chemotaxis.Paper2.IntervalDomainM.global_agmon_absorbed_interpolation_of_seed
    {p : CM2Params} {rho p0 C0 : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomain p u v)
    (hrho : 0 < rho)
    (hp0 : max 1 (rho * (p.N : ℝ) / 2) < p0)
    (hseed : ∀ t, 0 < t →
      intervalDomain.integral (fun x => (u t x) ^ p0) ≤ C0) :
    ∀ pExp, p0 ≤ pExp → ∀ eps > 0,
      ∃ Ceps : ℝ, ∀ t, 0 < t →
        intervalDomain.integral (fun x => (u t x) ^ (pExp + rho)) ≤
          eps * intervalDomain.integral (fun x =>
            (intervalDomain.gradNorm
              (fun y => (u t y) ^ (pExp / 2)) x) ^ 2) + Ceps := by sorry
