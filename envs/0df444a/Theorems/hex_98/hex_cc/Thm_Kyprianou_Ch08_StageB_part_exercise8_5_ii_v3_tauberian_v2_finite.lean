-- Prove2me | Theorems.hex_98.hex_cc.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_finite
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_finite
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T15:47:00.151164+00:00
-- url     : https://prove2.me/theorems/98cc0f2b-e844-5a77-9155-70eb5cb9ab23
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: monotone Tauberian step, finite limit case
-- statement:
--   Finite case of the monotone Tauberian step: if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G$ for all large $\beta$ and $\beta^2 G(\beta) - \beta f(0) \to L \in \mathbb{R}$, then the difference quotient $(f(h) - f(0))/h \to L$ as $h \downarrow 0$. Child of part_exercise8_5_ii_v3_tauberian_v2.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_finite :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (L : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β ^ 2 * G β - β * f 0) atTop (𝓝 L) →
  Kyprianou.Ch08.HasExtendedRightSlope f (L : EReal) := by
  sorry

end Kyprianou.Ch08.StageB
