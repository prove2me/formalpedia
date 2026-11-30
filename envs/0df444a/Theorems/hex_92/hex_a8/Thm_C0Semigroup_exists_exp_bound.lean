-- Prove2me | Theorems.hex_92.hex_a8.Thm_C0Semigroup_exists_exp_bound
-- name    : C0Semigroup.exists_exp_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:59:13.311996+00:00
-- url     : https://prove2.me/theorems/92a87c84-fbe3-5c39-a533-6f60295b2ca5
-- title:
--   C0 Semigroup: exists exp bound
-- statement:
--   Exponential bound: `‖T t‖ ≤ M * exp (ω * t)` for all `t ≥ 0`, with `ω ≥ 0`, `M ≥ 1`.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L80-L129
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Semigroup.lean#L80-L129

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

theorem C0Semigroup.exists_exp_bound [CompleteSpace X] :
    ∃ ω ≥ 0, ∃ M ≥ 1, ∀ t, 0 ≤ t → ‖S.T t‖ ≤ M * Real.exp (ω * t) := by sorry
