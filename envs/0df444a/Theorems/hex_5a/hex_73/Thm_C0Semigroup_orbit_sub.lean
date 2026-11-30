-- Prove2me | Theorems.hex_5a.hex_73.Thm_C0Semigroup_orbit_sub
-- name    : C0Semigroup.orbit_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:03.731927+00:00
-- url     : https://prove2.me/theorems/5a732438-2ad0-5b0c-99f1-3bbf465832d7
-- title:
--   C0 Semigroup: orbit sub
-- statement:
--   `T (a + h) y - T a y = T a (T h y - y)`
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L134-L136
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L134-L136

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

theorem C0Semigroup.orbit_sub (y : X) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    S.T (a + h) y - S.T a y = S.T a (S.T h y - y) := by sorry
