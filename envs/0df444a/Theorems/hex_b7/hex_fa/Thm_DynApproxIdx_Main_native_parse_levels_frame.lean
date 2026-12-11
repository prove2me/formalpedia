-- Prove2me | Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame
-- name    : DynApproxIdx.Main.native_parse_levels_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:10:14.04962+00:00
-- url     : https://prove2.me/theorems/b7fad5d6-0756-5f55-a85e-34d3cdf8580e
-- title:
--   The persistent parse survives any change that keeps its directory, records and companion records
-- statement:
--   If the placed records lie above the directory, any memory that agrees with the given one on the directory and record area below the cursor and on the companion records of both measured arenas keeps the persistent parse with the same rows, dictionaries and placed records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_d3.hex_c2.Def_DynApproxIdx_Main_NativeParseLevelsFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsFrame

theorem native_parse_levels_frame : NativeParseLevelsFrame.Spec := by sorry
end DynApproxIdx.Main
