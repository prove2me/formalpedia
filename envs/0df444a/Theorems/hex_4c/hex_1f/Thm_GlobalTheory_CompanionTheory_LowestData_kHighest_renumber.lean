-- Prove2me | Theorems.hex_4c.hex_1f.Thm_GlobalTheory_CompanionTheory_LowestData_kHighest_renumber
-- name    : GlobalTheory.CompanionTheory.LowestData.kHighest_renumber
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:23.113307+00:00
-- url     : https://prove2.me/theorems/4c1fe949-4bc2-5eb0-a50a-433dce5691c7
-- title:
--   Lowest Data: k Highest renumber
-- statement:
--   The Lowest Data construction uses the k Highest renumber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/KHighestRenumber.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/KHighestRenumber.lean#L16-L37

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_54.hex_6e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_KHighestRenumber
import Theorems.hex_9f.hex_36.Thm_GlobalTheory_LowestKTypeDetermines_eq_zero_of_nsq
import Theorems.hex_f6.hex_c4.Thm_GlobalTheory_LowestKTypeDetermines_lowK_add
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_LowestKTypeDetermines_nsq_add_cone
import Theorems.hex_55.hex_3a.Thm_GlobalTheory_LowestKTypeDetermines_nsq_comp
import Theorems.hex_6c.hex_22.Thm_GlobalTheory_LowestKTypeDetermines_rhoC_perm
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_LowestKTypeDetermines_strictAnti_add_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LowestData
open Formalism.REAL (KHighest)
open GlobalTheory.LowestKTypeDetermines (rhoC_perm lowK_add strictAnti_add_rho nsq_add_cone eq_zero_of_nsq nsq_comp)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LowestData.kHighest_renumber {V : Type} [AddCommGroup V] [Module ℂ V] (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) {s s' : Equiv.Perm (Fin n)}
    (hs : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b)
    (hs' : ∀ a b, a < b → ε (s' a) = ε (s' b) → s' a < s' b) {Λ : Fin n → ℝ} {v : V}
    (h : KHighest (ε ∘ s') (fun a b => E (s' a) (s' b)) Λ v) :
    KHighest (ε ∘ s) (fun a b => E (s a) (s b)) (Λ ∘ s'.symm ∘ s) v := by sorry
