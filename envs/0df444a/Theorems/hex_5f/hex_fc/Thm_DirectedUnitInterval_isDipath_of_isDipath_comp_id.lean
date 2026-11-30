-- Prove2me | Theorems.hex_5f.hex_fc.Thm_DirectedUnitInterval_isDipath_of_isDipath_comp_id
-- name    : DirectedUnitInterval.isDipath_of_isDipath_comp_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:19:20.927599+00:00
-- url     : https://prove2.me/theorems/5ffc93ea-68ff-5d2c-a86e-3f65b7d74f61
-- title:
--   Directed Unit Interval: is Dipath of is Dipath comp id
-- statement:
--   If `γ` is path and the identity path on I composed with `γ` is a directed path, then `γ` is a directed path.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L36-L43
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L36-L43

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval

theorem DirectedUnitInterval.isDipath_of_isDipath_comp_id {X : Type u} [DirectedSpace X] {x y : X} {γ : Path x y}
  (h : IsDipath $ IdentityPath.map γ.continuous_toFun) : IsDipath γ := by sorry
