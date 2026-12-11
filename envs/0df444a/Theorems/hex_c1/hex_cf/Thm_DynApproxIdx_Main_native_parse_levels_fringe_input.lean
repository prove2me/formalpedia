-- Prove2me | Theorems.hex_c1.hex_cf.Thm_DynApproxIdx_Main_native_parse_levels_fringe_input
-- name    : DynApproxIdx.Main.native_parse_levels_fringe_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T10:59:43.726471+00:00
-- url     : https://prove2.me/theorems/c1cf5a4c-bc70-53e6-944e-b4c3330e8aa5
-- title:
--   The persistent parse levels give the dual patch fringe input at every level
-- statement:
--   The persistent permanent parse in memory has a shared cursor, one measured arena and set of placed records for each parse mode (runs and halves), a directory of pass rows, and at every level the stored row and the level's dictionary tree placed at it, ready for lookup and root access, with faithful contexts and a healthy arena of the level's mode. Together with the window data of an edit at a level, it gives the input of the dual patch fringes at that level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_f0.hex_2d.Def_DynApproxIdx_Main_NativeParseLevels

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevels

theorem native_parse_levels_fringe_input : NativeParseLevels.Spec := by sorry
end DynApproxIdx.Main
