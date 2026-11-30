-- Prove2me | Theorems.hex_54.hex_4f.Thm_RamanujanNested_one_le_pow_of_one_lt
-- name    : RamanujanNested.one_le_pow_of_one_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:43.670232+00:00
-- url     : https://prove2.me/theorems/544f5d64-48ab-4681-bf89-d2e5af075f76
-- title:
--   Ramanujan Nested: one le pow of one lt
-- statement:
--   Elementary fact, proved from scratch (no dependency on a specific
--   Mathlib `one_le_pow`-style lemma name): for `r > 1`, `r^n ≥ 1` for every `n`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L116-L123
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L116-L123

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.one_le_pow_of_one_lt {r : ℝ} (hr : 1 < r) : ∀ n : ℕ, (1 : ℝ) ≤ r ^ n := by sorry
