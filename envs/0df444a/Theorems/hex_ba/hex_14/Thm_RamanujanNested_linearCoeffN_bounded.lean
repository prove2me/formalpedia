-- Prove2me | Theorems.hex_ba.hex_14.Thm_RamanujanNested_linearCoeffN_bounded
-- name    : RamanujanNested.linearCoeffN_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:55:58.02383+00:00
-- url     : https://prove2.me/theorems/ba1494a2-45f7-4b1a-b1af-7b902ba86cb7
-- title:
--   Ramanujan Nested: linear Coeff N bounded
-- statement:
--   Specialized to the canonical seed `T = 1`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainNthRoot.lean#L85-L88
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainNthRoot.lean#L85-L88

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_1c.hex_70.Def_RamanujanNested_LinearChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.linearCoeffN_bounded {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 1 ≤ m) (hN : 2 * m ≤ N)
    (d : ℕ) :
    0 ≤ rollUpN n (linearCoeff m N) 1 d ∧ rollUpN n (linearCoeff m N) 1 d ≤ N := by sorry
