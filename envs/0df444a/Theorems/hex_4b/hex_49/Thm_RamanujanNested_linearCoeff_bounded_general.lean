-- Prove2me | Theorems.hex_4b.hex_49.Thm_RamanujanNested_linearCoeff_bounded_general
-- name    : RamanujanNested.linearCoeff_bounded_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:55:09.340169+00:00
-- url     : https://prove2.me/theorems/4b495e72-11c8-552a-915c-b77735a59c3f
-- title:
--   Ramanujan Nested: linear Coeff bounded general
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneral.lean#L79-L81
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneral.lean#L79-L81

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Mathlib
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.linearCoeff_bounded_general {m N : ℝ} (hm : 0 < m) (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ truncRadical (linearCoeff m N) d ∧ truncRadical (linearCoeff m N) d ≤ N + 1 := by sorry
