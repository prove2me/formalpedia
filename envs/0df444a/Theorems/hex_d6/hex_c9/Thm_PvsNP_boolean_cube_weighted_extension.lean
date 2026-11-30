-- Prove2me | Theorems.hex_d6.hex_c9.Thm_PvsNP_boolean_cube_weighted_extension
-- name    : PvsNP.boolean_cube_weighted_extension
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T03:09:52.466682+00:00
-- url     : https://prove2.me/theorems/d6c91296-ba1f-46c5-9150-cd66cd9058d1
-- title:
--   A weighted Boolean-cube sum is one scaled multilinear evaluation
-- statement:
--   A product-weighted sum of labels on a finite Boolean cube equals the multilinear extension evaluated at weight divided by one plus weight, and multiplied by the product of one plus weight over all coordinates. Assume all those denominators are nonzero.
-- source:
--   Hrubeš, On hardness of multilinearization, Lemma 5. https://eccc.weizmann.ac.il/report/2015/067/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators

theorem PvsNP.boolean_cube_weighted_extension {Index FieldValue : Type}
    [Fintype Index] [DecidableEq Index] [Field FieldValue]
    (label : (Index → Bool) → FieldValue) (weight : Index → FieldValue)
    (nonzero : ∀ i, 1 + weight i ≠ 0) :
    (∑ a : Index → Bool, label a * ∏ i, if a i then weight i else 1) =
      (∏ i, (1 + weight i)) * ∑ a : Index → Bool, label a *
        ∏ i, if a i then weight i / (1 + weight i) else 1 - weight i / (1 + weight i) := by sorry
