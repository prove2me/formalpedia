-- Prove2me | Theorems.hex_a8.hex_40.Thm_SoficGroups_SourceCompressionMatching_card_symmDiff_add_twice_inter
-- name    : SoficGroups.SourceCompressionMatching.card_symmDiff_add_twice_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:27.902902+00:00
-- url     : https://prove2.me/theorems/a840444c-6de8-4980-bd7a-ccd1ace38bb1
-- title:
--   SoficGroups.SourceCompressionMatching.card_symmDiff_add_twice_inter
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.SourceCompressionMatching
open Filter Topology
open scoped BigOperators symmDiff

theorem SoficGroups.SourceCompressionMatching.card_symmDiff_add_twice_inter
    {V : Type*} [DecidableEq V] (C D : Finset V) :
    (C ∆ D).card + 2 * (C ∩ D).card = C.card + D.card := by sorry
