-- Prove2me | Theorems.hex_da.hex_e1.Thm_GlobalTheory_CompanionTheory_RgStepFam_exp_entry_bound
-- name    : GlobalTheory.CompanionTheory.RgStepFam.exp_entry_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:04:23.73408+00:00
-- url     : https://prove2.me/theorems/dae10f59-f535-5181-9634-a02e44ce820b
-- title:
--   Rg Step Fam: exp entry bound
-- statement:
--   The Rg Step Fam construction uses the exp entry bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L80-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FamilyInduction.lean#L80-L115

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

theorem GlobalTheory.CompanionTheory.RgStepFam.exp_entry_bound {A : Matrix (Fin n) (Fin n) ℂ} (hA : A * A * A = A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j,
      ‖NormedSpace.exp ((t : ℂ) • A) i j‖ ≤ C * Real.exp t ∧
      ‖NormedSpace.exp (-((t : ℂ) • A)) i j‖ ≤ C * Real.exp t := by sorry
