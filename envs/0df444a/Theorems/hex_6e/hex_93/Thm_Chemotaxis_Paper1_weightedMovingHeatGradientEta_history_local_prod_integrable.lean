-- Prove2me | Theorems.hex_6e.hex_93.Thm_Chemotaxis_Paper1_weightedMovingHeatGradientEta_history_local_prod_integrable
-- name    : Chemotaxis.Paper1.weightedMovingHeatGradientEta_history_local_prod_integrable
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:37:27.6923+00:00
-- url     : https://prove2.me/theorems/6e93e6e4-5567-5e67-b3be-e11a27d07b04
-- title:
--   Conditional local product integrability of the moving weighted heat gradient history
-- statement:
--   Let $\eta,c\in\mathbb R$ be the exponential weight parameter and frame speed, and let $a,r\in\mathbb R$ satisfy $a\le r$. Write $L^2=L^2(\mathbb R,dx;\mathbb R)$ for the real whole-line Lebesgue space, with $dx$ denoting Lebesgue measure. This conditional result assumes that $f(q,x)$ is a jointly measurable real function of time $q$ and position $x$, and that $F$ is an $L^2$-valued function on $\mathbb R$ such that, for each $q\in(a,r]$, $F(q)$ is represented by $f(q,\cdot)$ almost everywhere in space. For a positive lag $u$, define the pointwise gradient by $D_u v(x)=e^{(\eta^2-c\eta)u}\int_{\mathbb R}g'_u(x+(c-2\eta)u-y)v(y)\,dy$, where $v$ is a spatial function, $y$ is the integration variable, and $g'_u$ is the derivative in displacement of the Gaussian $g_u(w)=(4\pi u)^{-1/2}\exp(-w^2/(4u))$. Let $G_u$ denote the corresponding spatial gradient operator on $L^2$ for $u>0$ and the zero operator for $u\le0$. Assume that $q\mapsto G_{r-q}F(q)$ is Bochner integrable over $[a,r]$. Then for every Lebesgue-measurable set $A\subseteq\mathbb R$ of finite measure,
--
--   $$
--   (q,x)\longmapsto \mathbf 1_A(x)D_{r-q}(f(q,\cdot))(x)\quad\text{belongs to}\quad L^1\bigl((a,r]\times\mathbb R,\,dq\,dx\bigr).
--   $$
--
--   Here $\mathbf 1_A$ is the indicator of $A$, and $dq\,dx$ is the product of Lebesgue measure restricted to $(a,r]$ in time and Lebesgue measure on the whole line in space. The value of the pointwise expression at the zero lag $q=r$ does not affect this assertion.
--
--   The result gives absolute integrability of the pointwise gradient history on every spatial set of finite measure over the specified time interval.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientCandidateNatural.lean, lines 225-346, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_e1.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis

theorem Chemotaxis.Paper1.weightedMovingHeatGradientEta_history_local_prod_integrable
    {eta c a r : ℝ} (har : a ≤ r)
    {f : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hDint : IntervalIntegrable
      (fun q => weightedMovingHeatL2Gradient eta c (r - q) (F q))
      volume a r)
    (hjoint : Measurable (Function.uncurry f)) :
    ∀ A : Set ℝ, MeasurableSet A →
      (volume : Measure ℝ) A < ⊤ →
      Integrable
        (fun z : ℝ × ℝ => A.indicator
          (weightedMovingHeatGradientEta eta c (r - z.1) (f z.1)) z.2)
        ((volume.restrict (Set.Ioc a r)).prod volume) := by sorry
