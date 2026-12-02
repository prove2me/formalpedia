-- Prove2me | Theorems.hex_5a.hex_fc.Thm_sudoku16_xor_panel_catalogue_masks_12288_14335
-- name    : sudoku16_xor_panel_catalogue_masks_12288_14335
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:08:03.801028+00:00
-- url     : https://prove2.me/theorems/5afc904e-c01b-5038-ba4f-24d924abcc33
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 12288 through 14335
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 12,288 through 14,335.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_12288_14335 : sudoku16_xor_panel_catalogue_scan 11 12288=true := by sorry
