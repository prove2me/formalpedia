-- Prove2me | Theorems.hex_7d.hex_4b.Thm_Chemotaxis_Paper2_Lemma31Closure_boundary_max_point_right
-- name    : Chemotaxis.Paper2.Lemma31Closure.boundary_max_point_right
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:05:06.67227+00:00
-- url     : https://prove2.me/theorems/7d4b618b-fdb7-5f09-8fbf-df52c64b7aa3
-- title:
--   Conditional time derivative bound at a right Neumann endpoint maximum
-- statement:
--   Fix model parameters with a positive integer dimension parameter $N$, positive real parameters $\alpha,\gamma,m,\mu,\nu$, and nonnegative real parameters $a,b,\beta$. This result is conditional on the real chemotactic coefficient satisfying $\chi_0\le0$. Let $T>0$ and let $(u,v)$ be a classical solution on $(0,T)$ and $I=[0,1]$, with population density $u>0$ and chemical concentration $v\ge0$ at every point of the closed interval for every time in $(0,T)$. In the interior the functions satisfy $u_t=u_{xx}-\chi_0\partial_x\bigl(u v_x/(1+v)^\beta\bigr)+u(a-bu^\alpha)$ and $0=v_{xx}-\mu v+\nu u^\gamma$. Both satisfy homogeneous Neumann conditions $u_x=v_x=0$ at $x=0,1$. Subscripts denote partial derivatives. The parameters $a,b$ are the logistic growth and damping coefficients, $\alpha$ is the logistic exponent, $\beta$ is the sensitivity exponent, $\gamma$ is the chemical production exponent, and $\mu,\nu$ are the chemical decay and production coefficients.
--
--   For each real time $t$ with $0<t<T$, let $\widetilde u(t,y)$ equal $u(t,y)$ for $y\in I$ and zero for $y\notin I$. Suppose $\widetilde u(t,y)\le\widetilde u(t,1)$ for every $y\in\mathbb R$. With $r$ denoting the time variable at the fixed right endpoint, one has
--
--   $$
--   \left.\frac{d}{dr}\widetilde u(r,1)\right|_{r=t}
--   \le \widetilde u(t,1)\bigl(a-b\widetilde u(t,1)^\alpha\bigr).
--   $$
--
--   The inequality bounds the time derivative at the fixed right endpoint by the local logistic reaction when that endpoint is a spatial maximizer at the specified time.
-- source:
--   Chemotaxis/Paper2/IntervalLemma31Closure.lean, lines 340-552, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Set Filter Topology
open Chemotaxis

theorem Chemotaxis.Paper2.Lemma31Closure.boundary_max_point_right
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hχ : p.χ₀ ≤ 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hmaxlift : ∀ y, intervalDomainLift (u t) y ≤ intervalDomainLift (u t) 1) :
    deriv (fun r => intervalDomainLift (u r) 1) t
      ≤ intervalDomainLift (u t) 1
        * (p.a - p.b * (intervalDomainLift (u t) 1) ^ p.α) := by sorry
