-- Prove2me | Theorems.hex_c0.hex_ad.Thm_DynApproxIdx_Main_no_hamming_occurrence_of_long_pattern
-- name    : DynApproxIdx.Main.no_hamming_occurrence_of_long_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T14:46:39.051076+00:00
-- url     : https://prove2.me/theorems/c0ad6067-7dbe-5e41-a2b0-dcdc1c151c53
-- title:
--   A Hamming pattern longer than the text has no occurrence
-- statement:
--   Under the formal definition of a k-mismatch occurrence, every occurrence uses a text interval of length exactly equal to the pattern length. Therefore a pattern longer than the text has no k-mismatch occurrence, for every k.
-- source:
--   Immediate from the definition of OccH in DynApproxIdx_Main_Index.

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
open PMEdits.Main

namespace DynApproxIdx.Main

theorem no_hamming_occurrence_of_long_pattern (k : ℕ) (P T : List ℕ)
    (h : T.length < P.length) : OccH k P T = ∅ := by sorry

end DynApproxIdx.Main
