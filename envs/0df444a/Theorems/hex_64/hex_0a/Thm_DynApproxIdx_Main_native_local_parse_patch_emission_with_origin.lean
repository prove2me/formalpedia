-- Prove2me | Theorems.hex_64.hex_0a.Thm_DynApproxIdx_Main_native_local_parse_patch_emission_with_origin
-- name    : DynApproxIdx.Main.native_local_parse_patch_emission_with_origin
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:43:19.752402+00:00
-- url     : https://prove2.me/theorems/640a28f7-a9de-59b5-bc9a-e37c1a0fcee2
-- title:
--   Local patch emission keeps the provenance of its dictionary records
-- statement:
--   The native local patch emission on the word RAM has all the guarantees of the raw patch emission, and in addition every record of the extended dictionary that lies below the old heap cursor is a record of the input dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_fb.hex_63.Def_DynApproxIdx_Main_NativePatchEmissionOrigin

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePatchEmissionOrigin

theorem native_local_parse_patch_emission_with_origin : NativePatchEmissionOrigin.Spec := by sorry
end DynApproxIdx.Main
