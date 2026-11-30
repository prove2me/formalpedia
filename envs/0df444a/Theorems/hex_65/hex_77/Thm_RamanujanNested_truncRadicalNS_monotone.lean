-- Prove2me | Theorems.hex_65.hex_77.Thm_RamanujanNested_truncRadicalNS_monotone
-- name    : RamanujanNested.truncRadicalNS_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:10.108258+00:00
-- url     : https://prove2.me/theorems/65776d92-40e2-4055-ad82-0a995254a78c
-- title:
--   Ramanujan Nested: trunc Radical NS monotone
-- statement:
--   The Ramanujan Nested construction uses the trunc Radical NS monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L300-L304
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L300-L304

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset

theorem RamanujanNested.truncRadicalNS_monotone {n : ℕ} (hn : 2 ≤ n) {N : ℝ} (hN : 2 ≤ N) :
    Monotone (truncRadicalNS n N) := by sorry
