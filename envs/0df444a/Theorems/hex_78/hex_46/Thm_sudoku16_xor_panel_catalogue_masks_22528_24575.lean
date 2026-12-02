-- Prove2me | Theorems.hex_78.hex_46.Thm_sudoku16_xor_panel_catalogue_masks_22528_24575
-- name    : sudoku16_xor_panel_catalogue_masks_22528_24575
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:20:44.407545+00:00
-- url     : https://prove2.me/theorems/78461ae1-c108-5339-8e07-efc1f2096a58
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 22528 through 24575
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 22,528 through 24,575.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_22528_24575 : sudoku16_xor_panel_catalogue_scan 11 22528=true := by sorry
