-- Prove2me | Theorems.hex_c8.hex_7c.Thm_N4Code_not_even_three_weights_imp_class1_parity
-- name    : N4Code.not_even_three_weights_imp_class1_parity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:50.185307+00:00
-- url     : https://prove2.me/theorems/c87c69bf-c6e6-43b3-8b75-93df9931f724
-- title:
--   N4 Code: not even three weights imp class1 parity
-- statement:
--   If all three `cor:onepo` (Corollary 10) weights are odd then the code has Class-I parity.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3029-L3059
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean#L3029-L3059

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators

theorem N4Code.not_even_three_weights_imp_class1_parity (c1 c3 c5 c6 : ℕ)
    (hnA : ¬ Even (c1 + c3 + c5)) (hnB : ¬ Even (c1 + c5 + c6)) (hnC : ¬ Even (c1 + c3 + c6)) :
    Odd c1 ∧ ((Even c3 ∧ Even c5 ∧ Even c6) ∨ (Odd c3 ∧ Odd c5 ∧ Odd c6)) := by sorry
