-- Prove2me | Theorems.hex_ae.hex_54.Thm_UpperTheory_Gal_TypesAndIwahori_leviChar_apply
-- name    : UpperTheory.Gal.TypesAndIwahori.leviChar_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:18:51.376723+00:00
-- url     : https://prove2.me/theorems/ae5474b9-9c0c-5352-9cac-6d519c6ca054
-- title:
--   Types And Iwahori: levi Char apply
-- statement:
--   The Types And Iwahori construction uses the levi Char apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/HasTypeVecIff.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/HasTypeVecIff.lean#L22-L24

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_08.hex_da.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
import Definitions.hex_84.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_HasTypeVecIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n] {V : Type} [AddCommGroup V] [Module ℂ V]
omit [LinearOrder α]

theorem UpperTheory.Gal.TypesAndIwahori.leviChar_apply {R : Type} [CommRing R] (θ : α → Rˣ →* ℂˣ) (x : Levi R m) :
    leviChar m θ x = ∏ a, θ a (GeneralLinearGroup.det (x a)) := by sorry
