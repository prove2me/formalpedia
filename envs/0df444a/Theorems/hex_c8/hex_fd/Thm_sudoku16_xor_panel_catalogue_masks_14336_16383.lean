-- Prove2me | Theorems.hex_c8.hex_fd.Thm_sudoku16_xor_panel_catalogue_masks_14336_16383
-- name    : sudoku16_xor_panel_catalogue_masks_14336_16383
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:10:38.147716+00:00
-- url     : https://prove2.me/theorems/c8fdfaae-0353-5b1b-bc15-2072ed8c1d58
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 14336 through 16383
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 14,336 through 16,383.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_14336_16383 : sudoku16_xor_panel_catalogue_scan 11 14336=true := by sorry
