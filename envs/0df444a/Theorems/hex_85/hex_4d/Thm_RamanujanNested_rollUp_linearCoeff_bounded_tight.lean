-- Prove2me | Theorems.hex_85.hex_4d.Thm_RamanujanNested_rollUp_linearCoeff_bounded_tight
-- name    : RamanujanNested.rollUp_linearCoeff_bounded_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:37.804649+00:00
-- url     : https://prove2.me/theorems/854d58d0-a094-5483-8148-04174fb2076e
-- title:
--   Ramanujan Nested: roll Up linear Coeff bounded tight
-- statement:
--   **Moving-ceiling boundedness, tight version, for `0 < m ≤ 1`.** Same
--   shift-by-`m` recursive structure as `rollUp_linearCoeff_bounded` and
--   `rollUp_linearCoeff_bounded_general`, but with the *exact* minimal ceiling
--   `C(N) = N + tightShift m`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L110-L154
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L110-L154

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_linearCoeff_bounded_tight :
    ∀ (d : ℕ) (m N T : ℝ), 0 < m → m ≤ 1 → 2 * m ≤ N → 0 ≤ T → T ≤ N + tightShift m →
      0 ≤ rollUp (linearCoeff m N) T d ∧ rollUp (linearCoeff m N) T d ≤ N + tightShift m := by sorry
