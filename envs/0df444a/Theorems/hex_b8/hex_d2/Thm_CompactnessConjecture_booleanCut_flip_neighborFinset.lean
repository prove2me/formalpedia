-- Prove2me | Theorems.hex_b8.hex_d2.Thm_CompactnessConjecture_booleanCut_flip_neighborFinset
-- name    : CompactnessConjecture.booleanCut_flip_neighborFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:34.487131+00:00
-- url     : https://prove2.me/theorems/b8d264f9-d5e4-45a0-baeb-7948e8e42585
-- title:
--   CompactnessConjecture.booleanCut_flip_neighborFinset
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open CompactnessConjecture
noncomputable section
open Finset SimpleGraph
open scoped Classical

theorem CompactnessConjecture.booleanCut_flip_neighborFinset
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Bool) (v : V) :
    (booleanCut G (flipBooleanColor color v)).neighborFinset v =
      G.neighborFinset v \ (booleanCut G color).neighborFinset v := by sorry
