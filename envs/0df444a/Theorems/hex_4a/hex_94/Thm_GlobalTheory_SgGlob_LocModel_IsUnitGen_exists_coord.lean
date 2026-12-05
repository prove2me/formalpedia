-- Prove2me | Theorems.hex_4a.hex_94.Thm_GlobalTheory_SgGlob_LocModel_IsUnitGen_exists_coord
-- name    : GlobalTheory.SgGlob.LocModel.IsUnitGen.exists_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:51:13.451708+00:00
-- url     : https://prove2.me/theorems/4a94ce75-9c76-5b9b-9167-744c51a6487e
-- title:
--   Is Unit Gen: exists coord
-- statement:
--   The Is Unit Gen construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L364-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L364-L388

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord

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
variable {K B : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CommRing B] [Algebra K B] [TopologicalSpace B] [IsModuleTopology K B]
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace B] [IsModuleTopology K B]

theorem GlobalTheory.SgGlob.LocModel.IsUnitGen.exists_coord {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n) :
    ∃ f : B ≃ₗ[K] K × K, ∀ x, IsIntegral 𝒪[K] x ↔ (f x).1 ∈ 𝒪[K] ∧ (f x).2 ∈ 𝒪[K] := by sorry
