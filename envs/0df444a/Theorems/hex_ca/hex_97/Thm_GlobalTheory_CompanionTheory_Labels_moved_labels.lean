-- Prove2me | Theorems.hex_ca.hex_97.Thm_GlobalTheory_CompanionTheory_Labels_moved_labels
-- name    : GlobalTheory.CompanionTheory.Labels.moved_labels
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:15.810291+00:00
-- url     : https://prove2.me/theorems/ca97bab4-6bcb-5685-a2c4-4788337bef6d
-- title:
--   Labels: moved labels
-- statement:
--   The Labels construction uses the moved labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L51-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LabelTracking.lean#L51-L71

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_44.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LabelTracking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Labels
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec.J
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.Labels.moved_labels (χ₀ : Fin n → ℂ) (j : ℕ) : ∀ (ss : List (Fin n)) (χ : Fin n → ℂ) (Λ : Set (Fin n → Fin 3)),
    GoodPath χ ss → (∀ r s, r ≠ s → χ r = χ s → χ r = χ₀ r ∧ χ s = χ₀ s) →
    (∀ L ∈ Λ, IsLabel j L ∧ (deg χ₀ L).re < 0) →
    ∀ L ∈ moveIter χ Λ ss, IsLabel j L ∧ (deg χ₀ L).re < 0 := by sorry
