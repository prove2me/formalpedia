-- Prove2me | Theorems.hex_c1.hex_9f.Thm_RamanujanNested_targetCoeff_ratio_lt_one
-- name    : RamanujanNested.targetCoeff_ratio_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:02.022071+00:00
-- url     : https://prove2.me/theorems/c19fa79f-9c10-548c-b9fc-171f51022b1b
-- title:
--   Ramanujan Nested: target Coeff ratio lt one
-- statement:
--   The contraction ratio is strictly below `1`: `targetCoeff t < t` always
--   (the same fact underlying `Bounds.lean`'s `one_le_rStar`, specialized here).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L123-L128
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L123-L128

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetCoeff_ratio_lt_one {t : ℝ} (ht : 1 ≤ t) : targetCoeff t / t < 1 := by sorry
