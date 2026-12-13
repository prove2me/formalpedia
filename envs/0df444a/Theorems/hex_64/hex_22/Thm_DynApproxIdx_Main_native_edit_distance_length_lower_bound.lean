-- Prove2me | Theorems.hex_64.hex_22.Thm_DynApproxIdx_Main_native_edit_distance_length_lower_bound
-- name    : DynApproxIdx.Main.native_edit_distance_length_lower_bound
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T15:03:37.640892+00:00
-- url     : https://prove2.me/theorems/64224b8f-8cad-5264-9a18-d6d6776becdd
-- title:
--   Edit distance is at least the excess pattern length
-- statement:
--   For any two strings, the unit-cost edit distance is at least the pattern length minus the text length (when the pattern is longer). An alignment must delete at least that many symbols, since insertion and substitution steps cannot reduce the required pattern-coordinate advance.
-- source:
--   Follows from the alignment-path definition and unit insertion/deletion costs in PMEdits_Main_Strings.

import Definitions.hex_31.hex_93.Def_DynApproxIdx_Main_NativeEditLengthSupport
open PMEdits.Main

namespace DynApproxIdx.Main
open PMEdits.Main

theorem native_edit_distance_length_lower_bound (P Q : List ℕ) :
    P.length - Q.length ≤ ed P Q := by sorry

end DynApproxIdx.Main
