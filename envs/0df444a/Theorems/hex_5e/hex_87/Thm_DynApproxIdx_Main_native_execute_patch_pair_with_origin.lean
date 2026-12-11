-- Prove2me | Theorems.hex_5e.hex_87.Thm_DynApproxIdx_Main_native_execute_patch_pair_with_origin
-- name    : DynApproxIdx.Main.native_execute_patch_pair_with_origin
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:48:41.584747+00:00
-- url     : https://prove2.me/theorems/5e877c65-1433-51e7-b6bf-f0649aa71851
-- title:
--   Both patch windows keep the provenance and placement of the dictionary
-- statement:
--   If the input dictionary's records lie at or above cell 160 and the new window is ready after every provenance-preserving publication of the old window, then emitting both windows publishes them as before, the output dictionary is placed at the published root on the final memory with all records at or above cell 158, and its records below the old cursor are records of the input dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_0e.hex_5a.Def_DynApproxIdx_Main_NativeExecutePatchPairOrigin

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecutePatchPairOrigin

theorem native_execute_patch_pair_with_origin : NativeExecutePatchPairOrigin.Spec := by sorry
end DynApproxIdx.Main
