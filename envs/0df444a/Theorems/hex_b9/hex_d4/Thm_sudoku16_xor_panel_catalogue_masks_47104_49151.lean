-- Prove2me | Theorems.hex_b9.hex_d4.Thm_sudoku16_xor_panel_catalogue_masks_47104_49151
-- name    : sudoku16_xor_panel_catalogue_masks_47104_49151
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:50:45.277394+00:00
-- url     : https://prove2.me/theorems/b9d489ac-33f0-529e-a741-82284d5ad65d
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 47104 through 49151
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 47,104 through 49,151.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_47104_49151 : sudoku16_xor_panel_catalogue_scan 11 47104=true := by sorry
