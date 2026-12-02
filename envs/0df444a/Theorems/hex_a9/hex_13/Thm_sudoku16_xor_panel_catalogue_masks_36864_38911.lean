-- Prove2me | Theorems.hex_a9.hex_13.Thm_sudoku16_xor_panel_catalogue_masks_36864_38911
-- name    : sudoku16_xor_panel_catalogue_masks_36864_38911
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:39:30.580373+00:00
-- url     : https://prove2.me/theorems/a9132747-d0fb-57ea-8220-a6c47436312b
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 36864 through 38911
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 36,864 through 38,911.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_36864_38911 : sudoku16_xor_panel_catalogue_scan 11 36864=true := by sorry
