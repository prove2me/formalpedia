-- Prove2me | Theorems.hex_b3.hex_0a.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_approx
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_approx
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T15:58:47.289721+00:00
-- url     : https://prove2.me/theorems/b30a1c58-597e-545b-81ad-d97e30670eb9
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: polynomial step approximation (Bernstein)
-- statement:
--   Polynomial approximation of a step function on $[0,1]$: for $0 < a < b < 1$ and $\varepsilon > 0$ there is a polynomial $q$ with $q(0) = 0$, $q \ge 0$ on $[0,1]$, $q \le \mathbf{1}_{[a,b]} + \varepsilon$ on $[0,1]$, approximating $\mathbf{1}_{[a,b]}$ within $\varepsilon$ in both $L^1(du)$ and $L^1((-\log u)\,du)$. Via Bernstein polynomials of an explicit continuous majorant. Child of part_exercise8_5_ii_v3_tauberian_v2_sandwich.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_approx :
    ∀ (a b ε : ℝ), 0 < a → a < b → b < 1 → 0 < ε →
    ∃ q : Polynomial ℝ, q.coeff 0 = 0 ∧
      (∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ q.eval u) ∧
      (∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
        q.eval u ≤ (Set.Icc a b).indicator 1 u + ε) ∧
      (∫ u in Set.Icc (0 : ℝ) 1,
          |q.eval u - (Set.Icc a b).indicator 1 u| ∂volume < ε) ∧
      (∫ u in Set.Icc (0 : ℝ) 1,
          |q.eval u - (Set.Icc a b).indicator 1 u| * (-Real.log u) ∂volume < ε) := by
  sorry

end Kyprianou.Ch08.StageB
