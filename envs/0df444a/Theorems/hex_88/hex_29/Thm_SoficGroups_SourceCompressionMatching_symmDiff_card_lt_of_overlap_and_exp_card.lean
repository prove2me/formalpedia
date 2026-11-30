-- Prove2me | Theorems.hex_88.hex_29.Thm_SoficGroups_SourceCompressionMatching_symmDiff_card_lt_of_overlap_and_exp_card
-- name    : SoficGroups.SourceCompressionMatching.symmDiff_card_lt_of_overlap_and_exp_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:27.902902+00:00
-- url     : https://prove2.me/theorems/8829a2be-2f37-4df6-bcfd-ea44b3e57cb6
-- title:
--   SoficGroups.SourceCompressionMatching.symmDiff_card_lt_of_overlap_and_exp_card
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

theorem SoficGroups.SourceCompressionMatching.symmDiff_card_lt_of_overlap_and_exp_card
    {V : Type*} [DecidableEq V]
    (C D : Finset V) (H eta : ℝ)
    (hoverlap :
      (1 - eta) * (C.card : ℝ) ≤ ((C ∩ D).card : ℝ))
    (hcard : (D.card : ℝ) < Real.exp H * (C.card : ℝ)) :
    ((C ∆ D).card : ℝ) <
      (Real.exp H - 1 + 2 * eta) * (C.card : ℝ) := by sorry
