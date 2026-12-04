-- Prove2me | Theorems.hex_59.hex_ef.Thm_P2M_GlobalTheory_CompanionTheory_RgStepFam_mul_entry_le__75d60dea5503
-- name    : P2M_GlobalTheory_CompanionTheory_RgStepFam_mul_entry_le__75d60dea5503
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:30:23.68352+00:00
-- url     : https://prove2.me/theorems/59ef5183-3447-564d-a320-069fe23a3a30
-- title:
--   P2 M Global Theory Companion Theory Rg Step Fam mul entry le  75d60dea5503: P2 M Global Theory Companion Theory Rg Step Fam mul entry le  75d60dea5503
-- statement:
--   The P2 M Global Theory Companion Theory Rg Step Fam mul entry le  75d60dea5503 construction uses the P2 M Global Theory Companion Theory Rg Step Fam mul entry le  75d60dea5503 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L127-L135

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStepFam
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_RgStepFam_mul_entry_le__75d60dea5503 (x y : Matrix (Fin n) (Fin n) ℂ) {B : ℝ} (hy : ∀ i j, ‖y i j‖ ≤ B) (j k : Fin n) :
    ‖(y * x) j k‖ ≤ (∑ a, ∑ b, ‖x a b‖) * B := by sorry

alias «GlobalTheory».«CompanionTheory».«RgStepFam».«mul_entry_le'» := P2M_GlobalTheory_CompanionTheory_RgStepFam_mul_entry_le__75d60dea5503
