-- Prove2me | Theorems.hex_da.hex_5f.Thm_GlobalTheory_CompanionTheory_RightRule_mul_exp_entry
-- name    : GlobalTheory.CompanionTheory.RightRule.mul_exp_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:56:56.487796+00:00
-- url     : https://prove2.me/theorems/da5fc127-b4cc-5a0e-b18e-8291704754f1
-- title:
--   Right Rule: mul exp entry
-- statement:
--   The Right Rule construction uses the mul exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentRightRule.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentRightRule.lean#L34-L38

import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RightRule
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RightRule.mul_exp_entry (g Y : Matrix (Fin n) (Fin n) ℂ) (j i : Fin n) :
    HasDerivAt (fun t : ℝ => (g * NormedSpace.exp ((t : ℂ) • Y)) j i) ((g * Y) j i) 0 := by sorry
