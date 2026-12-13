-- Prove2me | Theorems.hex_8d.hex_b2.Thm_DynApproxIdx_Main_native_edit_occurrence_empty_of_long_pattern
-- name    : DynApproxIdx.Main.native_edit_occurrence_empty_of_long_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T15:05:47.74961+00:00
-- url     : https://prove2.me/theorems/8db21e91-a650-5017-9733-b3361297cb4c
-- title:
--   An edit pattern longer than the text by k has no occurrence
-- statement:
--   A substring of a text has length at most the text length. If the pattern is longer than the entire text by more than k, every such substring differs in length from the pattern by more than k. Since edit distance is at least the excess pattern length, no k-edit occurrence exists.
-- source:
--   Follows from the definition of Occ in PMEdits_Main_Strings and DynApproxIdx.Main.native_edit_distance_length_lower_bound.

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Theorems.hex_64.hex_22.Thm_DynApproxIdx_Main_native_edit_distance_length_lower_bound
open PMEdits.Main

namespace DynApproxIdx.Main
open PMEdits.Main

theorem native_edit_occurrence_empty_of_long_pattern (k : ℕ) (P T : List ℕ)
    (h : T.length + k < P.length) : Occ k P T = ∅ := by sorry

end DynApproxIdx.Main
