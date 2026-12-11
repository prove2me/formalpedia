-- Prove2me | Theorems.hex_bb.hex_b4.Thm_DynApproxIdx_Main_native_parse_image_fringe_input
-- name    : DynApproxIdx.Main.native_parse_image_fringe_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T10:58:35.169893+00:00
-- url     : https://prove2.me/theorems/bbb4a32b-26f1-57c8-b1e1-c4c52723d5bc
-- title:
--   The persistent parse image gives the dual patch fringe input at every level
-- statement:
--   The persistent permanent parse in memory consists of one measured arena with its cursor and placed records, a directory of pass rows, and at every level the stored row and the level's dictionary tree placed at it, ready for lookup and root access, with faithful parse contexts and a healthy arena. Together with the window data of an edit at a level, it gives the input of the dual patch fringes at that level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_3d.hex_04.Def_DynApproxIdx_Main_NativeParseImage

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseImage

theorem native_parse_image_fringe_input : NativeParseImage.Spec := by sorry
end DynApproxIdx.Main
