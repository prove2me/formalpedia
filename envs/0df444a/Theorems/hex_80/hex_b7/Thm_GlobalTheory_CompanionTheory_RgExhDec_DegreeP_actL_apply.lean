-- Prove2me | Theorems.hex_80.hex_b7.Thm_GlobalTheory_CompanionTheory_RgExhDec_DegreeP_actL_apply
-- name    : GlobalTheory.CompanionTheory.RgExhDec.DegreeP.actL_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:03.329971+00:00
-- url     : https://prove2.me/theorems/80b7b6ab-fe37-51c9-adae-0ae5a899f7d0
-- title:
--   Degree P: act L apply
-- statement:
--   The Degree P construction uses the act L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetDegree.lean#L83-L83

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhDec GlobalTheory.CompanionTheory.RgExhDec.DegreeP
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.CompanionTheory.RgExhDec.DegreeP.actL_apply (E : Fin n → Fin n → Module.End ℂ M) (Y) : actL E Y = actM E Y := by sorry
