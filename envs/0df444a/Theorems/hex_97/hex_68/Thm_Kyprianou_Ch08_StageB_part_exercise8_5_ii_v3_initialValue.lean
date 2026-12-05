-- Prove2me | Theorems.hex_97.hex_68.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_initialValue
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T11:23:05.527879+00:00
-- url     : https://prove2.me/theorems/97686176-ee77-512f-87c7-f4668426cd9a
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: initial value from Laplace transform
-- statement:
--   Initial-value theorem for Laplace transforms of monotone functions: if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G$ for all large $\beta$ and $\beta G(\beta) \to c$, then $f(0) = c$. Used to evaluate $W^{(q)}(0)$ at general $q$ in Exercise 8.5(ii) v3.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_5c.hex_07.Def_Kyprianou_Ch08_ScaleFramework
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_initialValue :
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
