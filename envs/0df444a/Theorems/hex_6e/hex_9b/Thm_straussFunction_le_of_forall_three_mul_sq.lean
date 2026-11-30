-- Prove2me | Theorems.hex_6e.hex_9b.Thm_straussFunction_le_of_forall_three_mul_sq
-- name    : straussFunction_le_of_forall_three_mul_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T08:44:49.856208+00:00
-- url     : https://prove2.me/theorems/6e9bb4d7-89af-412c-acf8-77c1238649bd
-- title:
--   strauss Function le of forall three mul sq: strauss Function le of forall three mul sq
-- statement:
--   The strauss Function le of forall three mul sq construction uses the strauss Function le of forall three mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/LovaszFunction.lean#L130-L137
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/LovaszFunction.lean#L130-L137

import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_56.hex_eb.Def_Polychromatic_LovaszFunction
set_option autoImplicit true
open Finset

theorem straussFunction_le_of_forall_three_mul_sq {k : ℕ} :
    straussFunction k ≤ 3 * k ^ 2 := by sorry
