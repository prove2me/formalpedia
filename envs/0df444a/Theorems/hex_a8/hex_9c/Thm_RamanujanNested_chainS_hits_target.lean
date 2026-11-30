-- Prove2me | Theorems.hex_a8.hex_9c.Thm_RamanujanNested_chainS_hits_target
-- name    : RamanujanNested.chainS_hits_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:01:03.098593+00:00
-- url     : https://prove2.me/theorems/a89c89aa-a0b8-47b6-93de-010d2ce7c1fb
-- title:
--   Ramanujan Nested: chain S hits target
-- statement:
--   The Ramanujan Nested construction uses the chain S hits target property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L114-L115
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L114-L115

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset

theorem RamanujanNested.chainS_hits_target (N : ℕ) : chainClosedFormS N 1 = (N : ℝ) := by sorry
