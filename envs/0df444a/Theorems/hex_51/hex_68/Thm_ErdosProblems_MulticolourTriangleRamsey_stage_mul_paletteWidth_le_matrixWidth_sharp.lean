-- Prove2me | Theorems.hex_51.hex_68.Thm_ErdosProblems_MulticolourTriangleRamsey_stage_mul_paletteWidth_le_matrixWidth_sharp
-- name    : ErdosProblems.MulticolourTriangleRamsey.stage_mul_paletteWidth_le_matrixWidth_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:17.142639+00:00
-- url     : https://prove2.me/theorems/51682c2a-ffa0-41ce-aaca-7d195a55f0b1
-- title:
--   ErdosProblems.MulticolourTriangleRamsey.stage_mul_paletteWidth_le_matrixWidth_sharp
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MulticolorTriangleRamsey | external Lean 4.33.1 validation; bundle SHA256 5e423a288537515dc44d408ae78404638fc8edef2d065a20614dd79cba62ea87

import Mathlib
import Definitions.hex_c1.hex_17.Def_MulticolorTriangleRamsey
set_option autoImplicit true
open ErdosProblems ErdosProblems.MulticolourTriangleRamsey
open Filter Finset SimpleGraph
open scoped Topology

theorem ErdosProblems.MulticolourTriangleRamsey.stage_mul_paletteWidth_le_matrixWidth_sharp (H : ℕ) (hH : 3 ≤ H) :
    H * paletteLogWidth H ≤ saturatedMatrixWidth H := by sorry
