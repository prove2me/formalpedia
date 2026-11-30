-- Prove2me | Theorems.hex_69.hex_81.Thm_OAI_SnakyCertificate_MilestoneChecks_block04_group02_correct
-- name    : OAI.SnakyCertificate.MilestoneChecks.block04_group02_correct
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-10-09T14:23:07.327055+00:00
-- url     : https://prove2.me/theorems/6981c798-afac-40e1-84fe-718977cba79a
-- title:
--   35-move certificate: exact rows 144–151
-- statement:
--   The original certificate rows 144 through 151 have their exact required sets, envelopes and heights and the specified subset/origin/height invariants. Nonbase entries have correct indices, nonempty term lists and backward references.
-- source:
--   https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/SnakyCertificate.lean

import Definitions.hex_e0.hex_24.Def_Snaky35Cache04
open OAI.SnakyCertificate.MilestoneChecks OAI.SnakyCertificate

theorem OAI.SnakyCertificate.MilestoneChecks.block04_group02_correct : (rowAt 144 = data_144 ∧ Good (rowAt 144) ∧ EntryGood 144) ∧ (rowAt 145 = data_145 ∧ Good (rowAt 145) ∧ EntryGood 145) ∧ (rowAt 146 = data_146 ∧ Good (rowAt 146) ∧ EntryGood 146) ∧ (rowAt 147 = data_147 ∧ Good (rowAt 147) ∧ EntryGood 147) ∧ (rowAt 148 = data_148 ∧ Good (rowAt 148) ∧ EntryGood 148) ∧ (rowAt 149 = data_149 ∧ Good (rowAt 149) ∧ EntryGood 149) ∧ (rowAt 150 = data_150 ∧ Good (rowAt 150) ∧ EntryGood 150) ∧ (rowAt 151 = data_151 ∧ Good (rowAt 151) ∧ EntryGood 151) ∧ True := by sorry
