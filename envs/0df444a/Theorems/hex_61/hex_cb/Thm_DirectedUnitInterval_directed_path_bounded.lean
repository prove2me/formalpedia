-- Prove2me | Theorems.hex_61.hex_cb.Thm_DirectedUnitInterval_directed_path_bounded
-- name    : DirectedUnitInterval.directed_path_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:19:20.935598+00:00
-- url     : https://prove2.me/theorems/61cb6771-51a4-5068-84b3-88f0409e4431
-- title:
--   Directed Unit Interval: directed path bounded
-- statement:
--   A directed path on I is bounded by its source and target
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L54-L55
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L54-L55

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval

theorem DirectedUnitInterval.directed_path_bounded {t₀ t₁ : I} {γ : Path t₀ t₁} (γ_dipath : IsDipath γ) : ∀ t, t₀ ≤ γ t ∧ γ t ≤ t₁ := by sorry
