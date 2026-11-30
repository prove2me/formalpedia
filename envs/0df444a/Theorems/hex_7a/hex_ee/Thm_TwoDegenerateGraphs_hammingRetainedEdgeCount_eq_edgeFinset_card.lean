-- Prove2me | Theorems.hex_7a.hex_ee.Thm_TwoDegenerateGraphs_hammingRetainedEdgeCount_eq_edgeFinset_card
-- name    : TwoDegenerateGraphs.hammingRetainedEdgeCount_eq_edgeFinset_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:42.805702+00:00
-- url     : https://prove2.me/theorems/7aee94c2-6fd8-4f4c-a1d4-358207d77fea
-- title:
--   TwoDegenerateGraphs.hammingRetainedEdgeCount_eq_edgeFinset_card
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology
attribute [local instance] Classical.propDecidable
open Classical

theorem TwoDegenerateGraphs.hammingRetainedEdgeCount_eq_edgeFinset_card
    (dimension radius : ℕ)
    (retained : Set (Bool × HammingWord dimension)) :
    hammingRetainedEdgeCount dimension radius retained =
      ((retainedHammingHost dimension radius retained).edgeFinset.card : ℝ) := by sorry
