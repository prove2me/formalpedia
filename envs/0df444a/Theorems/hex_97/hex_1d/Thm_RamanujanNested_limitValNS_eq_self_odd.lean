-- Prove2me | Theorems.hex_97.hex_1d.Thm_RamanujanNested_limitValNS_eq_self_odd
-- name    : RamanujanNested.limitValNS_eq_self_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:35.145792+00:00
-- url     : https://prove2.me/theorems/971dd137-2fc9-5401-92c0-a80f0b176255
-- title:
--   Ramanujan Nested: limit Val NS eq self odd
-- statement:
--   **The closing theorem: `L(N) = N` exactly, for every odd root order
--   `n ≥ 2` (i.e. `n ≥ 3`).** Same contradiction structure as
--   `limitValNS_eq_self_even`, with the extra fixed factor `1/2` from
--   `prodShrink_ge_half` absorbed into a doubled threshold for `j`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L868-L907
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L868-L907

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.limitValNS_eq_self_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N : ℝ} (hN : 2 ≤ N) :
    limitValNS n N = N := by sorry
