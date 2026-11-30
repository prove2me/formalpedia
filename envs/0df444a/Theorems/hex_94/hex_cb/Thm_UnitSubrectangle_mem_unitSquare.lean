-- Prove2me | Theorems.hex_94.hex_cb.Thm_UnitSubrectangle_mem_unitSquare
-- name    : UnitSubrectangle.mem_unitSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:09:25.605138+00:00
-- url     : https://prove2.me/theorems/94cbb77b-4c8f-5ee8-9c79-11db7306a6f6
-- title:
--   Unit Subrectangle: mem unit Square
-- statement:
--   The Unit Subrectangle construction uses the mem unit Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L120-L123
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L120-L123

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
set_option autoImplicit true
universe u
open scoped unitInterval
open UnitSubrectangle
open Set

theorem UnitSubrectangle.mem_unitSquare (t : I × I) : t ∈ UnitSubrectangle zero_lt_one zero_lt_one := by sorry
