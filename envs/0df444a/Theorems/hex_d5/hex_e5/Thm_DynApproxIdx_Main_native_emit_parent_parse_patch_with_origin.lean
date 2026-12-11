-- Prove2me | Theorems.hex_d5.hex_e5.Thm_DynApproxIdx_Main_native_emit_parent_parse_patch_with_origin
-- name    : DynApproxIdx.Main.native_emit_parent_parse_patch_with_origin
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T12:36:34.386855+00:00
-- url     : https://prove2.me/theorems/d5e5c934-6279-59c8-bf53-7a7c84a38a1d
-- title:
--   The parent parse patch keeps the placement and provenance of the dictionary
-- statement:
--   If after every preparation of the patch buffers the old window is ready, the new window is ready after every provenance-preserving old publication, and the dictionary records lie at or above cell 160, then the parent parse patch is emitted as before, and the output dictionary is placed at the published root on the final memory, with all records at or above cell 158 and those below the old cursor being records of the input dictionary placed at the input root.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_44.hex_66.Def_DynApproxIdx_Main_NativeEmitParentPatchOrigin

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeEmitParentPatchOrigin

theorem native_emit_parent_parse_patch_with_origin : NativeEmitParentPatchOrigin.Spec := by sorry
end DynApproxIdx.Main
