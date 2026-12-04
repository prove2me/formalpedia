-- Prove2me | Theorems.hex_62.hex_8a.Thm_GlobalTheory_Published_CycPerfd_Model_eps_ne_one
-- name    : GlobalTheory.Published.CycPerfd.Model.eps_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:39:04.183316+00:00
-- url     : https://prove2.me/theorems/628aac67-6c59-5662-91d6-6b4b0eaee29c
-- title:
--   Model: eps ne one
-- statement:
--   The Model construction uses the eps ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L24-L29

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CycPerfd GlobalTheory.Published.CycPerfd.Model
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.Published.CycPerfd.Model.eps_ne_one (S : CycPerfd p) : S.ε ≠ 1 := by sorry
