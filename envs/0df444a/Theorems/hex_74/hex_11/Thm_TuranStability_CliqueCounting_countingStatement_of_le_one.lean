-- Prove2me | Theorems.hex_74.hex_11.Thm_TuranStability_CliqueCounting_countingStatement_of_le_one
-- name    : TuranStability.CliqueCounting.countingStatement_of_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:41.878806+00:00
-- url     : https://prove2.me/theorems/74114f8f-7acc-5ce0-967d-5ea5b21bd3ef
-- title:
--   Clique Counting: counting Statement of le one
-- statement:
--   The Clique Counting construction uses the counting Statement of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean#L75-L85
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean#L75-L85

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.CliqueCounting.countingStatement_of_le_one {r : ℕ} (hr : r ≤ 1) : CountingStatement G r := by sorry

alias «CliqueCounting».«countingStatement_of_le_one» := TuranStability.CliqueCounting.countingStatement_of_le_one
