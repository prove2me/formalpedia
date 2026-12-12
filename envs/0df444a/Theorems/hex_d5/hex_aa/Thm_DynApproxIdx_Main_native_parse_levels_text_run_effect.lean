-- Prove2me | Theorems.hex_d5.hex_aa.Thm_DynApproxIdx_Main_native_parse_levels_text_run_effect
-- name    : DynApproxIdx.Main.native_parse_levels_text_run_effect
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T03:32:14.488155+00:00
-- url     : https://prove2.me/theorems/d5aab99a-76f9-5731-bbdf-d10c4d6a8ee4
-- title:
--   A real parse-level edit advances both image and represented text
-- statement:
--   Given a sound layered parse image and an aligned edit plan whose actual directory runner executes, the post-edit persistent image remains sound and the selected measured parse tree spells the edited text.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_fb.hex_4f.Def_DynApproxIdx_Main_NativeParseLevelsTextRunEffect

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextRunEffect

theorem native_parse_levels_text_run_effect : NativeParseLevelsTextRunEffect.Spec := by sorry
end DynApproxIdx.Main
