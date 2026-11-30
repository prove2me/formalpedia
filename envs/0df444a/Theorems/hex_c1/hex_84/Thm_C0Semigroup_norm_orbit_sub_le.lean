-- Prove2me | Theorems.hex_c1.hex_84.Thm_C0Semigroup_norm_orbit_sub_le
-- name    : C0Semigroup.norm_orbit_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:07.872133+00:00
-- url     : https://prove2.me/theorems/c1846fbf-3347-4dba-befa-7b6675524276
-- title:
--   C0 Semigroup: norm orbit sub le
-- statement:
--   `‖T (a + h) y - T a y‖ ≤ ‖T a‖ ‖T h y - y‖`
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L139-L142
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L139-L142

module
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_b8.hex_b5.Def_ALCS_Background_Semigroup
set_option autoImplicit true
@[expose] public section
public section
open Filter Topology
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
open C0Semigroup
variable (S : C0Semigroup 𝕜 X)

theorem C0Semigroup.norm_orbit_sub_le (y : X) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    ‖S.T (a + h) y - S.T a y‖ ≤ ‖S.T a‖ * ‖S.T h y - y‖ := by sorry
