-- Prove2me | Theorems.hex_b1.hex_f4.Thm_dense_denseCountable
-- name    : dense_denseCountable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:06.389368+00:00
-- url     : https://prove2.me/theorems/b1f49a42-820d-5426-bb07-579e9899a9e9
-- title:
--   dense dense Countable
-- statement:
--   The source theorem `dense_denseCountable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/DenseCountable.lean#L22-L24

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# A dense countable subset of a second-countable topological space

-/

theorem dense_denseCountable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    Dense (denseCountable T) := by sorry
