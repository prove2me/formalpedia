-- Prove2me | Theorems.hex_61.hex_cb.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_unram
-- name    : GlobalTheory.SgGlob.LocModel.IsUnitGen.unram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:51:32.106601+00:00
-- url     : https://prove2.me/theorems/61cbe5aa-2e9f-5bd6-976a-18d94a80be8f
-- title:
--   Is Unit Gen: unram
-- statement:
--   The Is Unit Gen construction uses the unram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L145-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L145-L197

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h

theorem GlobalTheory.SgGlob.LocModel.IsUnitGen.unram (O : Subring B) (hO : ∀ x, x ∈ O ↔ IsIntegral 𝒪[K] x) (ϖ : 𝒪[K]) (hϖ : Prime ϖ) (x : B) (hx : x ∈ O)
    (hxx : x * x ∈ Submodule.span O {algebraMap K B ϖ}) : x ∈ Submodule.span O {algebraMap K B ϖ} := by sorry
