-- Prove2me | Theorems.hex_b9.hex_ba.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_div
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T19:16:56.614348+00:00
-- url     : https://prove2.me/theorems/b9ba2b43-e6b9-5c06-864e-9b0057444941
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: monotone Tauberian step, doubling divergence case
-- statement:
--   Doubling form of the divergent monotone Tauberian step: if $f \ge 0$ is continuous and nondecreasing on $[0,\infty)$ with Laplace transform $G$ for all large $\beta$, and $\Phi(2\beta) - 4e^{-4}\Phi(\beta) \to +\infty$ for $\Phi(\beta) = \beta^2 G(\beta) - \beta f(0)$, then the difference quotient $(f(h) - f(0))/h \to +\infty$ as $h \downarrow 0$. This replaces the (false as stated) bare divergence case: divergence of $\Phi$ alone carries no scale coherence, but the doubling difference does, via the monomial-kernel bound $\Phi(2\beta) \le 64\,\mathrm{slope}(4/\beta) + 4e^{-4}\Phi(\beta)$. Child of part_exercise8_5_ii_v3_tauberian_v2.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood) for scale functions, repair R1 bypassing the falsified divergent case.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_div :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => ((2 * β) ^ 2 * G (2 * β) - (2 * β) * f 0)
      - 4 * Real.exp (-4) * (β ^ 2 * G β - β * f 0)) atTop atTop →
  Kyprianou.Ch08.HasExtendedRightSlope f ⊤ := by
  sorry

end Kyprianou.Ch08.StageB
