-- Prove2me | Theorems.hex_74.hex_4e.Thm_PvsNP_late_query_distinct_tag_count
-- name    : PvsNP.late_query_distinct_tag_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T02:29:36.689298+00:00
-- url     : https://prove2.me/theorems/744e6ce3-8820-4402-bd60-4f0e6a1998c5
-- title:
--   A selected-index challenge reuses exactly one matching tag
-- statement:
--   A finite family contributes one tagged value per index, and a challenge contributes distinct tagged values at a selected index. The union cardinality is the sum of the family and challenge cardinalities, minus one exactly when the selected family value belongs to the challenge.
-- source:
--   Block-counting step of a late INDEX embedding into small-slack Gap-MCSP.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

theorem PvsNP.late_query_distinct_tag_count {Index Value : Type}
    [Fintype Index] [DecidableEq Index] [DecidableEq Value]
    (data : Index → Value) (selected : Index) (challenge : Finset Value) :
    ((Finset.univ.image (fun i => (i, data i))) ∪
        (challenge.image (fun v => (selected, v)))).card +
      (if data selected ∈ challenge then 1 else 0) =
        Fintype.card Index + challenge.card := by sorry
