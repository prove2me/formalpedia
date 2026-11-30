-- Prove2me | Theorems.hex_9e.hex_97.Thm_P2M_GlobalTheory_Models_SubModel_IsHom_comp__d8b4154acf4f
-- name    : P2M_GlobalTheory_Models_SubModel_IsHom_comp__d8b4154acf4f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:30:51.970997+00:00
-- url     : https://prove2.me/theorems/9e977819-d1fd-5e24-a02b-8a1695382630
-- title:
--   P2 M Global Theory Models Sub Model Is Hom comp  d8b4154acf4f: P2 M Global Theory Models Sub Model Is Hom comp  d8b4154acf4f
-- statement:
--   The P2 M Global Theory Models Sub Model Is Hom comp  d8b4154acf4f construction uses the P2 M Global Theory Models Sub Model Is Hom comp  d8b4154acf4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelPreimageOfInjectiveFinDimRepModelHom.lean#L49-L53

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_2c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapExactMiddleStatement
import Definitions.hex_e6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelPreimageOfInjectiveFinDimRepModelHom
import Theorems.hex_42.hex_80.Thm_P2M_ReciprocityTheory_Gal_ContAction_comp__44f330b68efd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.SubModel
variable {k G : Type} [Field k] [Group G]

theorem P2M_GlobalTheory_Models_SubModel_IsHom_comp__d8b4154acf4f {A B C : Ob k G} {f : (Fin A.m → k) →ₗ[k] (Fin B.m → k)}
    {g : (Fin B.m → k) →ₗ[k] (Fin C.m → k)} (hf : IsHom A B f) (hg : IsHom B C g) : IsHom A C (g ∘ₗ f) := by sorry

alias «GlobalTheory».«Models».«SubModel».«IsHom».«comp'» := P2M_GlobalTheory_Models_SubModel_IsHom_comp__d8b4154acf4f
