-- Prove2me | Theorems.hex_c7.hex_83.Thm_RamanujanNested_linearCoeff_bounded
-- name    : RamanujanNested.linearCoeff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:55:19.65271+00:00
-- url     : https://prove2.me/theorems/c783b05e-c190-4bb8-a410-7368a4a431b0
-- title:
--   Ramanujan Nested: linear Coeff bounded
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L101-L103
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L101-L103

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.linearCoeff_bounded {m N : ℝ} (hm : 1 ≤ m) (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ truncRadical (linearCoeff m N) d ∧ truncRadical (linearCoeff m N) d ≤ N := by sorry
