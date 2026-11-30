-- Prove2me | Theorems.hex_ca.hex_65.Thm_RamanujanNested_primeCoeff_bounded
-- name    : RamanujanNested.primeCoeff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:07.158016+00:00
-- url     : https://prove2.me/theorems/ca65b1cf-7e0f-5268-b08b-6e7919228410
-- title:
--   Ramanujan Nested: prime Coeff bounded
-- statement:
--   Concrete instantiation: `r = 4`, `A = 17` satisfies `rollUp_geomBounded`'s
--   hypotheses (`1 ≤ 17*(17-16) = 17`), and `primeCoeff_le_pow` supplies exactly
--   the growth bound `primeCoeff k ≤ 4^(0+k)` needed at the top level (`i = 0`).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L195-L205
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChain.lean#L195-L205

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

theorem RamanujanNested.primeCoeff_bounded (d : ℕ) :
    0 ≤ truncRadical primeCoeff d ∧ truncRadical primeCoeff d ≤ 17 := by sorry
