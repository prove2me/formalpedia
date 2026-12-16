-- Prove2me | Theorems.hex_55.hex_0d.Thm_AoP005_schwartz_differentiation_closed
-- name    : AoP005.schwartz_differentiation_closed
-- status  : Proved
-- author  : @LG
-- created : 2026-12-16T17:24:32.233221+00:00
-- url     : https://prove2.me/theorems/550d348a-8f90-519f-bac7-83d44e9332f1
-- title:
--   Building block — differentiation preserves Schwartz
-- statement:
--   Directional differentiation maps Schwartz functions to Schwartz functions (Mathlib's SchwartzMap.fderivCLM). The momentum-operator building block of AoP #005 question 3.
-- source:
--   https://assumptionsofphysics.org/problems/005-BetterQuantumStateSpace

import Mathlib

namespace AoP005
theorem schwartz_differentiation_closed (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = fderiv ℝ (⇑f) x v := by sorry
end AoP005
