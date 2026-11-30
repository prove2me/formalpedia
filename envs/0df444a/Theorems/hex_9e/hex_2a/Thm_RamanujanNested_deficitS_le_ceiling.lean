-- Prove2me | Theorems.hex_9e.hex_2a.Thm_RamanujanNested_deficitS_le_ceiling
-- name    : RamanujanNested.deficitS_le_ceiling
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:35.244802+00:00
-- url     : https://prove2.me/theorems/9e2a1c68-48d0-4969-a3f3-11e0226cbfc9
-- title:
--   Ramanujan Nested: deficit S le ceiling
-- statement:
--   The Ramanujan Nested construction uses the deficit S le ceiling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L401-L403
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L401-L403

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.deficitS_le_ceiling {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    deficitS n N ≤ N - 1 := by sorry
