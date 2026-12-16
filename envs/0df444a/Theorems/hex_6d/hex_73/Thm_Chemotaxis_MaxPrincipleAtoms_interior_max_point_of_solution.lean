-- Prove2me | Theorems.hex_6d.hex_73.Thm_Chemotaxis_MaxPrincipleAtoms_interior_max_point_of_solution
-- name    : Chemotaxis.MaxPrincipleAtoms.interior_max_point_of_solution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:04:36.82004+00:00
-- url     : https://prove2.me/theorems/6d73b572-2006-55bd-ab47-a6de22f2ba5e
-- title:
--   Conditional logistic upper bound at an interior spatial maximum
-- statement:
--   Let $u$ and $v$ be real-valued population density and chemical concentration, respectively, defined for real time and spatial position in $[0,1]$. Let $T>0$ be the terminal time of the classical solution. For every $0<r<T$ and every $y\in[0,1]$, assume $u(r,y)>0$ and $v(r,y)\ge 0$. In the open interval, the equations are $u_t=u_{yy}-\chi_0 D+u(a-bu^\alpha)$ and $0=v_{yy}-\mu v+\nu u^\gamma$, where $u_t$ is the time derivative, the subscript $yy$ denotes the second spatial derivative, and $D$ is the spatial divergence of the chemotactic flux with sensitivity factor $(1+v)^{-\beta}$. Both fields have zero outward normal derivative at $0$ and $1$ for every $0<r<T$. The real parameters satisfy $a,b\ge 0$ for growth and damping, $\alpha>0$ for the damping exponent, $\mu>0$ for chemical decay, $\nu>0$ for chemical production, $\gamma>0$ for the production exponent, and $\beta\ge 0$ for the sensitivity exponent. The model parameters also include a positive integer $N$ and a positive real $m$, neither of which appears explicitly in the estimate.
--
--   The estimate is conditional on the real chemotactic coefficient satisfying $\chi_0\le 0$. Fix $0<t<T$ and then $x\in(0,1)$ such that $u(t,y)\le u(t,x)$ for every $y\in[0,1]$. Then
--   $$
--   \partial_t u(t,x)\le u(t,x)\bigl(a-bu(t,x)^\alpha\bigr).
--   $$
--
--   This is a pointwise upper bound by the logistic reaction on the time derivative at a fixed interior point attaining the global spatial maximum at time $t$.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMaxPointSolution.lean, lines 115-240, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2 Filter Topology
open Chemotaxis

theorem Chemotaxis.MaxPrincipleAtoms.interior_max_point_of_solution
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    {x : intervalDomainPoint}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hint : x.1 ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ y, u t y ≤ u t x) :
    intervalDomain.timeDeriv u t x
      ≤ intervalDomainLift (u t) x.1
        * (p.a - p.b * (intervalDomainLift (u t) x.1) ^ p.α) := by sorry
