-- Prove2me | Theorems.hex_84.hex_b6.Thm_PvsNP_unit_head_range_and_first_exit
-- name    : PvsNP.unit_head_range_and_first_exit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:12:40.500207+00:00
-- url     : https://prove2.me/theorems/84b60249-ab87-54a3-ba6b-1b44fb30f453
-- title:
--   Exact visited interval and first exit of a unit-step head
-- statement:
--   Consider an integer head moved by a list of signed unit displacements, allowing stationary steps. Compute the total displacement and the lowest and highest partial displacements by a right fold, counting the empty prefix. The visited positions are exactly the integers between the resulting extrema shifted by the start. If one further unit step exits a prescribed closed interval after all the earlier positions stayed inside it, that step departs from the lower endpoint to the left or the upper endpoint to the right. An additional condition on the arrival interval is preserved by this equivalent description.
-- source:
--   Exact signed prefix bounds for compressed native head motion.

import Mathlib

set_option autoImplicit false

theorem PvsNP.unit_head_range_and_first_exit
    (start lower upper nextLower nextUpper move : ℤ) (steps : List ℤ)
    (unitSteps : ∀ d ∈ steps, -1 ≤ d ∧ d ≤ 1)
    (unitExit : -1 ≤ move ∧ move ≤ 1) :
    let extrema := steps.foldr (fun (d : ℤ) (later : ℤ × ℤ × ℤ) =>
      (d + later.1, min 0 (d + later.2.1), max 0 (d + later.2.2))) (0, 0, 0)
    let visited := steps.scanl (· + ·) start
    let departure := start + extrema.1
    let arrival := departure + move
    (∀ x : ℤ, x ∈ visited ↔ start + extrema.2.1 ≤ x ∧ x ≤ start + extrema.2.2) ∧
    (((∀ x ∈ visited, lower ≤ x ∧ x ≤ upper) ∧
      (arrival < lower ∨ upper < arrival) ∧ nextLower ≤ arrival ∧ arrival ≤ nextUpper) ↔
      (lower ≤ start + extrema.2.1 ∧ start + extrema.2.2 ≤ upper) ∧
      ((departure = lower ∧ move = -1) ∨ (departure = upper ∧ move = 1)) ∧
      nextLower ≤ arrival ∧ arrival ≤ nextUpper) := by sorry
