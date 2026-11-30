-- Prove2me | Theorems.hex_82.hex_4b.Thm_GlobalTheory_CompanionTheory_ArrCount_exists_unique_param
-- name    : GlobalTheory.CompanionTheory.ArrCount.exists_unique_param
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:32.99252+00:00
-- url     : https://prove2.me/theorems/824b2142-43f3-5020-a347-24de858751d1
-- title:
--   Arr Count: exists unique param
-- statement:
--   The Arr Count construction uses the exists unique param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUniqueParam.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUniqueParam.lean#L8-L38

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_16.hex_b6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsUniqueParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArrCount

theorem GlobalTheory.CompanionTheory.ArrCount.exists_unique_param {n : ℕ} (χ : Fin n → ℂ) (hχ : Function.Injective χ)
    (h : ∀ a, (χ a).im = 0 ∧ ∃ m : ℤ, (χ a).re - ((n : ℝ) - 1) / 2 = m) :
    ∃ μ : Fin n → ℝ, ∀ m : Fin n → ℝ,
      (Formalism.QuantumDeterminants.IsHCParam m ∧ ∃ τ : Equiv.Perm (Fin n), ∀ a, ((m a : ℝ) : ℂ) = χ (τ a)) ↔ m = μ := by sorry
