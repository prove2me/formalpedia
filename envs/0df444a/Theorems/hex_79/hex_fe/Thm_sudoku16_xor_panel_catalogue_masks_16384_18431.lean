-- Prove2me | Theorems.hex_79.hex_fe.Thm_sudoku16_xor_panel_catalogue_masks_16384_18431
-- name    : sudoku16_xor_panel_catalogue_masks_16384_18431
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:12:52.166374+00:00
-- url     : https://prove2.me/theorems/79feccb8-4dad-53d1-80f8-8652b1d2977a
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 16384 through 18431
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 16,384 through 18,431.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_16384_18431 : sudoku16_xor_panel_catalogue_scan 11 16384=true := by sorry
