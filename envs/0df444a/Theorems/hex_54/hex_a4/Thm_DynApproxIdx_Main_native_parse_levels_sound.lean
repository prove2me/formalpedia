-- Prove2me | Theorems.hex_54.hex_a4.Thm_DynApproxIdx_Main_native_parse_levels_sound
-- name    : DynApproxIdx.Main.native_parse_levels_sound
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T15:42:21.004073+00:00
-- url     : https://prove2.me/theorems/54a4f75c-5223-5598-9f33-532365fdfa56
-- title:
--   Local edit plans preserve soundness at every parse level
-- statement:
--   If every parse level stores a sound ordered-name tree, then repairing one level preserves soundness of the family, provided the plan's source tree is exactly the one stored at that level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_6a.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsSound

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsSound

theorem native_parse_levels_sound : NativeParseLevelsSound.Spec := by sorry
end DynApproxIdx.Main
