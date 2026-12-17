-- Prove2me | Theorems.hex_7a.hex_f5.Thm_GlobalTheory_LeviRelation_ratVal_prod
-- name    : GlobalTheory.LeviRelation.ratVal_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:31:03.927485+00:00
-- url     : https://prove2.me/theorems/7af5f592-8191-5d37-9148-fc6cce606013
-- title:
--   Levi Relation: rat Val prod
-- statement:
--   The Levi Relation construction uses the rat Val prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L38-L47

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonic
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.CxPts
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviRelation
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ}

theorem GlobalTheory.LeviRelation.ratVal_prod {ι : Type} (s : Finset ι) {y : Pts Y σ} (u : ι → Y.Fn)
    (h : ∀ i ∈ s, UnitAt (under y) (u i)) : ratVal (∏ i ∈ s, u i) y = ∏ i ∈ s, ratVal (u i) y := by sorry
