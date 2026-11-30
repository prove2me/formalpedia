-- Prove2me | Theorems.hex_9c.hex_91.Thm_RamanujanNested_rollUpN_linearCoeff_bounded
-- name    : RamanujanNested.rollUpN_linearCoeff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:55:17.660617+00:00
-- url     : https://prove2.me/theorems/9c91741f-d6d1-51eb-8bcd-c8da2a1d14bc
-- title:
--   Ramanujan Nested: roll Up N linear Coeff bounded
-- statement:
--   **Moving-ceiling boundedness, unbounded linear family, any root order.**
--   Same shift-by-`m` structure as `rollUp_linearCoeff_bounded`
--   (`LinearChain.lean`), with `rollUpN`/`rpow` in place of `rollUp`/`sqrt`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainNthRoot.lean#L37-L82
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainNthRoot.lean#L37-L82

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_1c.hex_70.Def_RamanujanNested_LinearChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUpN_linearCoeff_bounded (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d : ℕ) (m N T : ℝ), 1 ≤ m → 2 * m ≤ N → 0 ≤ T → T ≤ N →
      0 ≤ rollUpN n (linearCoeff m N) T d ∧ rollUpN n (linearCoeff m N) T d ≤ N := by sorry
