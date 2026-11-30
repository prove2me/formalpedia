-- Prove2me | Theorems.hex_58.hex_f3.Thm_DirectedUnitInterval_directed_of_monotone
-- name    : DirectedUnitInterval.directed_of_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:19:22.905049+00:00
-- url     : https://prove2.me/theorems/58f33fb1-8af8-529e-aa70-31d9b96bfbf6
-- title:
--   Directed Unit Interval: directed of monotone
-- statement:
--   A continuous map from I to I that is monotone is directed
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L50-L51
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_unit_interval.lean#L50-L51

import Definitions.hex_ee.hex_0f.Def_Lean4_constructions
import Definitions.hex_ed.hex_61.Def_Lean4_directed_unit_interval
set_option autoImplicit true
open scoped unitInterval
universe u
open DirectedUnitInterval

theorem DirectedUnitInterval.directed_of_monotone (f : C(I, I)) (hf_mono : Monotone f) : DirectedMap.Directed f := by sorry
