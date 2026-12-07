-- Prove2me | Theorems.hex_4a.hex_1e.Thm_LawsOfForm_steps_of_steps
-- name    : LawsOfForm.steps_of_steps
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:45:57.037489+00:00
-- url     : https://prove2.me/theorems/4a1ea431-ba94-5218-8f3f-e51660b1eb57
-- title:
--   Chapter 6 — Steps taken in the indication of steps make the calculus inconsistent
-- statement:
--   Read steps as elements of a monoid, a step followed by a step as their product, and no step as the unit. If two steps in one direction are one step, and a step followed by its retracing is no step, then a step is no step. Each of the two rules alone keeps a step distinct from no step.
-- source:
--   G. Spencer-Brown, Laws of Form, first American edition, Julian Press, New York, 1972. Chapter 6, pp. 36-37: 'if we allow steps in the indication of steps, we find that the resulting calculus is inconsistent'; read as a monoid of steps.

import Mathlib.Algebra.Group.Defs

set_option autoImplicit false

namespace LawsOfForm
theorem steps_of_steps :
    (∀ (M : Type) [Monoid M] (f b : M), f * f = f → f * b = 1 → f = 1) ∧
    (∃ (M : Type) (_ : Monoid M) (f : M), f * f = f ∧ f ≠ 1) ∧
    (∃ (M : Type) (_ : Monoid M) (f b : M), f * b = 1 ∧ f ≠ 1) := by sorry
end LawsOfForm
