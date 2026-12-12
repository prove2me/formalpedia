-- Prove2me | Theorems.hex_94.hex_33.Thm_GlobalTheory_CompanionTheory_RgStart_monic_eval_capP
-- name    : GlobalTheory.CompanionTheory.RgStart.monic_eval_capP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:00:37.134178+00:00
-- url     : https://prove2.me/theorems/9433d6c8-d821-555f-b1b6-5288ce803e69
-- title:
--   Rg Start: monic eval cap P
-- statement:
--   The Rg Start construction uses the monic eval cap P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfCommute.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfCommute.lean#L19-L38

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_9a.hex_0b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_HarishChandraModulesIndefiniteUnitaryGroup
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRep
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactTypeInCompactStableSubmodule
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_05.hex_4a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStart
open Formalism.REAL (GlRel KHighest IsWeight qdet)
open CompanionTheory.D.LK (IsKMod)
open CompanionTheory.RgExh

theorem GlobalTheory.CompanionTheory.RgStart.monic_eval_capP : ∀ (n : ℕ) (p : ℂ[X]), p.Monic → p.natDegree = n →
    ∃ χ : Fin n → ℂ, ∀ Y : ℂ, p.eval Y = Formalism.QuantumDeterminants.capP χ Y
  := by sorry
