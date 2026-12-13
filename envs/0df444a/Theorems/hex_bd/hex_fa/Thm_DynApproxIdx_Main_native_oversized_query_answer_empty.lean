-- Prove2me | Theorems.hex_bd.hex_fa.Thm_DynApproxIdx_Main_native_oversized_query_answer_empty
-- name    : DynApproxIdx.Main.native_oversized_query_answer_empty
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T15:09:31.728288+00:00
-- url     : https://prove2.me/theorems/bdfaa40e-b103-5c0d-b2f1-06a4b55a2f6d
-- title:
--   Oversized approximate queries have the empty answer
-- statement:
--   For mismatch queries, any pattern longer than the whole text has no occurrence. For edit queries, any pattern longer than the whole text by more than k also has no occurrence. Thus every such oversized query has the empty list as a correct answer, whether it requests one occurrence or all occurrences.
-- source:
--   Combines the `OccH` definition with the edit-distance lower bound in PMEdits_Main_Strings.

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Theorems.hex_c0.hex_ad.Thm_DynApproxIdx_Main_no_hamming_occurrence_of_long_pattern
import Theorems.hex_8d.hex_b2.Thm_DynApproxIdx_Main_native_edit_occurrence_empty_of_long_pattern
open PMEdits.Main

namespace DynApproxIdx.Main
open PMEdits.Main

theorem native_oversized_query_answer_empty (k : ℕ) (P T : List ℕ) (κ : QKind)
    (hH : (κ = .oneH ∨ κ = .allH) → T.length < P.length)
    (hE : (κ = .oneE ∨ κ = .allE) → T.length + k < P.length) :
    AnswerOK k P T [] κ := by sorry

end DynApproxIdx.Main
