-- Prove2me | Theorems.hex_51.hex_5b.Thm_ThreeFlow_exists_good_removal
-- name    : ThreeFlow.exists_good_removal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:59.118956+00:00
-- url     : https://prove2.me/theorems/515b8ec4-39c2-5c3a-8d26-49b9fa15fa05
-- title:
--   Three Flow: exists good removal
-- statement:
--   The Three Flow construction uses the exists good removal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L51-L61
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L51-L61

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.exists_good_removal {d : ℕ} {b : ZMod 3} (h : CutOK d b) (h40 : ¬ (d = 4 ∧ b = 0)) :
    ∃ c : ZMod 3, c ≠ 0 ∧ CutOK (d - 1) (b - c) := by sorry
