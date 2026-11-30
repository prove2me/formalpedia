-- Prove2me | Theorems.hex_cc.hex_54.Thm_TwoDegenerateGraphs_pairParentCoordinateSupport_card_add
-- name    : TwoDegenerateGraphs.pairParentCoordinateSupport_card_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:40.940432+00:00
-- url     : https://prove2.me/theorems/cc5427c8-6383-4c67-be73-1b7f69981e32
-- title:
--   TwoDegenerateGraphs.pairParentCoordinateSupport_card_add
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology

theorem TwoDegenerateGraphs.pairParentCoordinateSupport_card_add
    {parentCount dimension : ℕ}
    (parents : Fin parentCount → HammingWord dimension)
    (coordinate : Fin dimension) :
    (pairParentCoordinateSupport parents coordinate false).card +
      (pairParentCoordinateSupport parents coordinate true).card =
        parentCount := by sorry
