-- Prove2me | Theorems.hex_ca.hex_e8.Thm_GlobalTheory_Published_CycPerfd_Model_baseChange_clause_inhabited
-- name    : GlobalTheory.Published.CycPerfd.Model.baseChange_clause_inhabited
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:46.126579+00:00
-- url     : https://prove2.me/theorems/cae8a680-5eae-5b1c-a032-d64b2121e827
-- title:
--   Model: base Change clause inhabited
-- statement:
--   The Model construction uses the base Change clause inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L69-L73

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange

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

theorem GlobalTheory.Published.CycPerfd.Model.baseChange_clause_inhabited : ∃ (S : CycPerfd p) (α : Ainf p S.R →+* Ainf p S.R), S.Over S α ∧ S.ε ≠ 1 ∧
    ∃ j : PDivGroup.mu p S.R ⟶ (PDivGroup.mu p S.R).baseChange S.R,
      ∀ n, j.app n (1 ⊗ₜ AddMonoidAlgebra.single 1 1) = AddMonoidAlgebra.single 1 1 := by sorry
