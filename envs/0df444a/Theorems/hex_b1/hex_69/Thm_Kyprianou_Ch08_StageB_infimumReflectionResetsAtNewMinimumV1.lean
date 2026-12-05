-- Prove2me | Theorems.hex_b1.hex_69.Thm_Kyprianou_Ch08_StageB_infimumReflectionResetsAtNewMinimumV1
-- name    : Kyprianou.Ch08.StageB.infimumReflectionResetsAtNewMinimumV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:45:48.429213+00:00
-- url     : https://prove2.me/theorems/b169c43f-52f0-5b87-acd9-ddd43c55bca1
-- title:
--   Infimum reflection resets at a new record low
-- statement:
--   If a compactly bounded-below real path attains a running minimum at r and its value is at or below the initial offset −x, its subsequent infimum reflection is identical to the zero-start reflection of the increments shifted at r.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.infimumReflectionResetsAtNewMinimumV1 (f : ℝ≥0 → ℝ) (x : ℝ) (r : ℝ≥0)
    (hB : ∀ t : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = f s})
    (hmin : ∀ s : ℝ≥0, s ≤ r → f r ≤ f s) (hrx : f r ≤ -x) :
    ∀ t : ℝ≥0, reflectAtInf (fun s (_ : Unit) => f s) x (r+t) () =
      reflectAtInf (fun s (_ : Unit) => f (r+s) - f r) 0 t () := by sorry
