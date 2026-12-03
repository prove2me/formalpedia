-- Prove2me | Theorems.hex_bc.hex_26.Thm_LoeffenRenaud2010_lemma23
-- name    : LoeffenRenaud2010.lemma23
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:06:35.938162+00:00
-- url     : https://prove2.me/theorems/bc263dbe-7a87-5f71-a349-e722c1b5f4d7
-- title:
--   Lemma 2.3: log-convex derivatives, increments and pointwise limits
-- statement:
--   (i) For any differentiable function $f$ on $(0,\infty)$, $f'$ is log-convex if and only if $x\mapsto f(x+h)-f(x)$ is log-convex on $(0,\infty)$ for every $h>0$. (ii) If differentiable functions $g_n$ on $(0,\infty)$ converge pointwise to a differentiable function $f$, and each $g_n'$ is log-convex, then $f'$ is log-convex.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 12–13.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.lemma23
 :
    (∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Ioi 0) →
      (LoeffenRenaud2010.LogConvex (deriv f) ↔
        ∀ h > (0 : ℝ), LoeffenRenaud2010.LogConvex (fun x => f (x+h)-f x))) ∧
    (∀ (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ),
      DifferentiableOn ℝ f (Ioi 0) →
      (∀ n, DifferentiableOn ℝ (g n) (Ioi 0)) →
      (∀ x > (0 : ℝ), Tendsto (fun n => g n x) atTop (𝓝 (f x))) →
      (∀ n, LoeffenRenaud2010.LogConvex (deriv (g n))) →
      LoeffenRenaud2010.LogConvex (deriv f)) := by sorry
