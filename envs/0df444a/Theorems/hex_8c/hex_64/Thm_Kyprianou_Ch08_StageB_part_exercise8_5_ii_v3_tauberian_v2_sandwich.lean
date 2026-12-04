-- Prove2me | Theorems.hex_8c.hex_64.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_sandwich
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_sandwich
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T15:58:24.737461+00:00
-- url     : https://prove2.me/theorems/8c640411-b27e-5f53-b6bf-8f1a59a0885f
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: Tauberian monotone sandwich
-- statement:
--   Monotone sandwich for the Tauberian step: given kernel convergence for all polynomials $p$ with $p(0) = 0$, monotonicity of $f$ traps the difference quotient $(f(h) - f(0))/h$ between kernel averages concentrated at $t = 1\pm\delta$ (in the variable $t = \beta x$), and the sharp constant follows. Child of part_exercise8_5_ii_v3_tauberian_v2_finite.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_sandwich :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (L : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  (  ∀ p : Polynomial ℝ, p.coeff 0 = 0 →
    Tendsto (fun β : ℝ => β ^ 2 * ∫ x in Set.Ioi (0 : ℝ),
        p.eval (Real.exp (-β * x)) * (f x - f 0) ∂volume) atTop
      (𝓝 (L * ∫ t in Set.Ioi (0 : ℝ), t * p.eval (Real.exp (-t)) ∂volume))) →
  Kyprianou.Ch08.HasExtendedRightSlope f (L : EReal) := by
  sorry

end Kyprianou.Ch08.StageB
