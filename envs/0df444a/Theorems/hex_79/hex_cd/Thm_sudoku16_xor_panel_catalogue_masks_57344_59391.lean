-- Prove2me | Theorems.hex_79.hex_cd.Thm_sudoku16_xor_panel_catalogue_masks_57344_59391
-- name    : sudoku16_xor_panel_catalogue_masks_57344_59391
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T15:06:47.999172+00:00
-- url     : https://prove2.me/theorems/79cd4674-7317-5be2-a86e-a4002e84c745
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 57344 through 59391
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 57,344 through 59,391.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_57344_59391 : sudoku16_xor_panel_catalogue_scan 11 57344=true := by sorry
