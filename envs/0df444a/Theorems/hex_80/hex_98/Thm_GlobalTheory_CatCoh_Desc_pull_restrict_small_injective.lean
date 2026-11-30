-- Prove2me | Theorems.hex_80.hex_98.Thm_GlobalTheory_CatCoh_Desc_pull_restrict_small_injective
-- name    : GlobalTheory.CatCoh.Desc.pull_restrict_small_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:06:27.955077+00:00
-- url     : https://prove2.me/theorems/8098835b-3ba4-42fa-9f47-e0a6becf75d4
-- title:
--   Desc: pull restrict small injective
-- statement:
--   The Desc construction uses the pull restrict small injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingH1InvertingMorphisms.lean#L92-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishingH1InvertingMorphisms.lean#L92-L112

import Mathlib
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_95.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingH1InvertingMorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Filter
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.CatCoh.Desc
universe v u w
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ CommAlgCat.{0} R)
open Classical

theorem GlobalTheory.CatCoh.Desc.pull_restrict_small_injective (P : ObjectProperty C) (hP : ∀ S S', (S ⟶ S') → P S → P S')
    (sep : ∀ T, Sep F fun S (_ : T ⟶ S) ↦ P S) (glue : ∀ T, Glue F fun S (_ : T ⟶ S) ↦ P S)
    (van : ∀ T, Van1 F fun S (_ : T ⟶ S) ↦ P S) :
    Function.Injective (CoefMap.restrict F P.ι).pull2 := by sorry
