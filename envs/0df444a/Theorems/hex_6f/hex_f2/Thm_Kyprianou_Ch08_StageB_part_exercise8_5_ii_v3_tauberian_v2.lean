-- Prove2me | Theorems.hex_6f.hex_f2.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T13:25:38.208651+00:00
-- url     : https://prove2.me/theorems/6ff2cede-ac22-5862-81cd-ecb4549f7e7a
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: monotone Tauberian step (clean preamble)
-- statement:
--   Monotone Tauberian theorem (Hardy-Littlewood form): if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G(\beta) = \int_0^\infty e^{-\beta x} f(x)\,dx$ for all large $\beta$, and $\beta^2 G(\beta) - \beta f(0)$ converges in $\overline{\mathbb{R}}$ to $d$, then the difference quotient $(f(h) - f(0))/h$ converges to $d$ in $\overline{\mathbb{R}}$ as $h \downarrow 0$. This is the Laplace-to-slope Tauberian step needed for Exercise 8.5(ii) v3. Clean-preamble republication of part_exercise8_5_ii_v3_tauberian (whose preamble imported a broken definition module).
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2 :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (d : EReal),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => ((β ^ 2 * G β - β * f 0 : ℝ) : EReal)) atTop (𝓝 d) →
  Kyprianou.Ch08.HasExtendedRightSlope f d := by
  sorry

end Kyprianou.Ch08.StageB
