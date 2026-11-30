-- Prove2me | Theorems.hex_c5.hex_1e.Thm_RamanujanNested_chain_hits_target
-- name    : RamanujanNested.chain_hits_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:40.473529+00:00
-- url     : https://prove2.me/theorems/c51e8f6c-9c58-50c8-b7a0-3bfb37001e69
-- title:
--   Ramanujan Nested: chain hits target
-- statement:
--   In particular, `R_1 = N`: the identity chain closes exactly at the target,
--   which is the numerical phenomenon documented in Table 1 (the "Rolling
--   construction" column hitting the target `N` exactly at every depth). Holds for
--   every `N`, not only `N ≥ 2` — unlike `chain_satisfies_recursion`, no square
--   root needs inverting here.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChain.lean#L57-L61
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChain.lean#L57-L61

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.chain_hits_target (N : ℕ) :
    chainClosedForm N 1 = (N : ℝ) := by sorry
