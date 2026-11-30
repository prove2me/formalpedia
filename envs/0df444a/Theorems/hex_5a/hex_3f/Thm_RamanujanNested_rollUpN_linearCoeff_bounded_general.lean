-- Prove2me | Theorems.hex_5a.hex_3f.Thm_RamanujanNested_rollUpN_linearCoeff_bounded_general
-- name    : RamanujanNested.rollUpN_linearCoeff_bounded_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:59:31.166751+00:00
-- url     : https://prove2.me/theorems/5a3f6488-db7f-5301-9246-64fadf112cc3
-- title:
--   Ramanujan Nested: roll Up N linear Coeff bounded general
-- statement:
--   **Moving-ceiling boundedness, ALL positive slopes, any root order.**
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneralNthRoot.lean#L27-L72
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneralNthRoot.lean#L27-L72

module
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_98.hex_65.Def_RamanujanNested_LinearChainGeneralNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUpN_linearCoeff_bounded_general (n : ℕ) (hn : 2 ≤ n) :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → 2 * m ≤ N → 0 ≤ T → T ≤ N + 1 →
      0 ≤ rollUpN n (linearCoeff m N) T d ∧ rollUpN n (linearCoeff m N) T d ≤ N + 1 := by sorry
