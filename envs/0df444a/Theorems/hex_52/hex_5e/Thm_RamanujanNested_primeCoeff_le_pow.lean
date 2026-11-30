-- Prove2me | Theorems.hex_52.hex_5e.Thm_RamanujanNested_primeCoeff_le_pow
-- name    : RamanujanNested.primeCoeff_le_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:54:40.129478+00:00
-- url     : https://prove2.me/theorems/525e27a0-7f0d-5c29-814a-4d5c6302452f
-- title:
--   Ramanujan Nested: prime Coeff le pow
-- statement:
--   Global growth bound: `primeCoeff k ≤ 4^k` for every `k`, including the
--   dummy `k = 0` case (`0 ≤ 4^0 = 1`).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L104-L112
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L104-L112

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

theorem RamanujanNested.primeCoeff_le_pow (k : ℕ) : primeCoeff k ≤ (4 : ℝ) ^ k := by sorry
