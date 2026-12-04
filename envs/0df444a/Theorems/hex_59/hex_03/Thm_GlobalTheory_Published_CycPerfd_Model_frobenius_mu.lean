-- Prove2me | Theorems.hex_59.hex_03.Thm_GlobalTheory_Published_CycPerfd_Model_frobenius_mu
-- name    : GlobalTheory.Published.CycPerfd.Model.frobenius_mu
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:45.262206+00:00
-- url     : https://prove2.me/theorems/5903ff44-6989-5e1f-909a-1bee5be35841
-- title:
--   Model: frobenius mu
-- statement:
--   The Model construction uses the frobenius mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L11-L19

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

theorem GlobalTheory.Published.CycPerfd.Model.frobenius_mu (S : CycPerfd p) :
    frobenius (Sandwich.mu S.ε) = frobenius (xi S.ε) * Sandwich.mu S.ε := by sorry
