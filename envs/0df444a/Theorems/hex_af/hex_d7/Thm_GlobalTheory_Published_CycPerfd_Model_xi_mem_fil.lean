-- Prove2me | Theorems.hex_af.hex_d7.Thm_GlobalTheory_Published_CycPerfd_Model_xi_mem_fil
-- name    : GlobalTheory.Published.CycPerfd.Model.xi_mem_fil
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:05:48.258434+00:00
-- url     : https://prove2.me/theorems/afd73f4f-2e20-56f0-a5f6-bb7b8591d8b6
-- title:
--   Model: xi mem fil
-- statement:
--   The Model construction uses the xi mem fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/BaseChangeClauseInhabited.lean#L75-L81

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_5b.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BaseChangeClauseInhabited_ea626e8b773844a4
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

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

theorem GlobalTheory.Published.CycPerfd.Model.xi_mem_fil (h : PrismaticDieudonnePerfd) (S : CycPerfd p) (G : PDivGroup p S.R) :
    ∃ (M : ModuleCat.{0} (Ainf p S.R)) (φ : M →ₛₗ[(frobenius : Ainf p S.R →+* Ainf p S.R)] M)
      (lie : M →ₛₗ[fontaineTheta S.R p] G.dual.Lie), Function.Surjective lie ∧
      (∀ m, lie m = 0 ↔ ∃ n, φ m = frobenius (xi S.ε) • n) ∧ ∀ m, lie (xi S.ε • m) = 0 := by sorry
