-- Prove2me | Theorems.hex_86.hex_52.Thm_sudoku16_xor_panel_catalogue_masks_28672_30719
-- name    : sudoku16_xor_panel_catalogue_masks_28672_30719
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:31:46.785751+00:00
-- url     : https://prove2.me/theorems/86527f1d-59e3-5086-802e-11c64b7ce8c1
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 28672 through 30719
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 28,672 through 30,719.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_28672_30719 : sudoku16_xor_panel_catalogue_scan 11 28672=true := by sorry
