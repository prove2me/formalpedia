-- Prove2me | Theorems.hex_52.hex_ea.Thm_GlobalTheory_LeviRelation_neg_lnN_genAt
-- name    : GlobalTheory.LeviRelation.neg_lnN_genAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:35:25.938594+00:00
-- url     : https://prove2.me/theorems/52ea9874-db82-5a93-a190-3896a9b3c283
-- title:
--   Levi Relation: neg ln N gen At
-- statement:
--   The Levi Relation construction uses the neg ln N gen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L71-L87

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonic
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn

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
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {σ : F →+* ℂ} {C : CxSt F}

theorem GlobalTheory.LeviRelation.neg_lnN_genAt {Δ : Y.Dv} (m : C.Met Y σ Δ) {f : Y.Fn} {y : Pts Y σ}
    (hf : Δ.GeneratesAt (under y) f) (hp : PosAt m y) :
    -lnN m (genAt Δ (under y)) y =
      -lnN m f y + Real.log ‖ratVal (f * (eqn Δ (under y) : Y.Fn)) y‖ := by sorry
