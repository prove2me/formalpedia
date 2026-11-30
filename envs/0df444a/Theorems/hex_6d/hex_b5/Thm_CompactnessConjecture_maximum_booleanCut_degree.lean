-- Prove2me | Theorems.hex_6d.hex_b5.Thm_CompactnessConjecture_maximum_booleanCut_degree
-- name    : CompactnessConjecture.maximum_booleanCut_degree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:34.487131+00:00
-- url     : https://prove2.me/theorems/6db5cffb-1a17-4047-8cdd-4ffa3363b81f
-- title:
--   CompactnessConjecture.maximum_booleanCut_degree
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open CompactnessConjecture
noncomputable section
open Finset SimpleGraph
open scoped Classical

theorem CompactnessConjecture.maximum_booleanCut_degree
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Bool)
    (hmax : ∀ other : V → Bool,
      (booleanCut G other).edgeFinset.card ≤
        (booleanCut G color).edgeFinset.card)
    (v : V) :
    G.degree v ≤ 2 * (booleanCut G color).degree v := by sorry
