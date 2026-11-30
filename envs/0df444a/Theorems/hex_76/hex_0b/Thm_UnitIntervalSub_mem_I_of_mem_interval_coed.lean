-- Prove2me | Theorems.hex_76.hex_0b.Thm_UnitIntervalSub_mem_I_of_mem_interval_coed
-- name    : UnitIntervalSub.mem_I_of_mem_interval_coed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:09:26.188261+00:00
-- url     : https://prove2.me/theorems/760b5db2-30b6-5060-8547-680f4398f3bd
-- title:
--   Unit Interval Sub: mem I of mem interval coed
-- statement:
--   The Unit Interval Sub construction uses the mem I of mem interval coed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L53-L56
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean#L53-L56

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
set_option autoImplicit true
universe u
open scoped unitInterval
open UnitIntervalSub
open Set

theorem UnitIntervalSub.mem_I_of_mem_interval_coed {t : ℝ} {n i : ℕ} (hi : i < n.succ) (h : t ∈ Icc ((i:ℝ)/(↑n+1)) ((↑i+1)/(↑n+1))) :
    t ∈ I := by sorry
