-- Prove2me | Theorems.hex_75.hex_b1.Thm_DynApproxIdx_Main_native_standard_arenas_separated
-- name    : DynApproxIdx.Main.native_standard_arenas_separated
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:19:55.304337+00:00
-- url     : https://prove2.me/theorems/75b16872-b810-592c-9f04-d8b1e0e57e54
-- title:
--   The standard measured arenas are separated
-- statement:
--   With the run companion plane at U and the half companion plane at 34U, the two standard measured arenas are separated once their shared jobs region starts at or above 66U+32: every jobs region lies above both companion planes and the planes are disjoint.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_b2.hex_fa.Def_DynApproxIdx_Main_NativeStandardArenasSeparated

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeStandardArenasSeparated

theorem native_standard_arenas_separated : NativeStandardArenasSeparated.Spec := by sorry
end DynApproxIdx.Main
