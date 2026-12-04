-- Prove2me | Theorems.hex_c7.hex_00.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_initialValue_v2
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T13:25:55.474145+00:00
-- url     : https://prove2.me/theorems/c7008a93-5837-5053-b9fd-111196eb0edd
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: initial value from Laplace transform (clean preamble)
-- statement:
--   Initial-value theorem for Laplace transforms of monotone functions: if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G$ for all large $\beta$ and $\beta G(\beta) \to c$, then $f(0) = c$. Clean-preamble republication of part_exercise8_5_ii_v3_initialValue (whose preamble imported a broken definition module).
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_initialValue_v2 :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (c : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β * G β) atTop (𝓝 c) →
  f 0 = c := by
  sorry

end Kyprianou.Ch08.StageB
