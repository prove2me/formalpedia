-- Prove2me | Theorems.hex_8a.hex_7b.Thm_GreedyUniformity_mixedSpiderNoncenterFormula_eq
-- name    : GreedyUniformity.mixedSpiderNoncenterFormula_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:03.159907+00:00
-- url     : https://prove2.me/theorems/8a7b682e-85d8-53b0-ae3d-b4e47315cc65
-- title:
--   Greedy Uniformity: mixed Spider Noncenter Formula eq
-- statement:
--   The non-centre closed form in the exact quotient presentation frozen in B2.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L37-L47
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderFormula.lean#L37-L47

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderNoncenterFormula_eq
    (k l j : ℕ) :
    mixedSpiderNoncenterFormula k l j =
      (l + 2 * j : ℚ) /
        ((2 ^ k : ℚ) * (l + 2 * j + 1 : ℚ)) := by sorry
