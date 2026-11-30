-- Prove2me | Theorems.hex_69.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_unit_of_span_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unit_of_span_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:44:20.340807+00:00
-- url     : https://prove2.me/theorems/6995c1be-ca8e-4cda-ac86-2f7da857cbb9
-- title:
--   Gen Model: unit of span eq
-- statement:
--   The Gen Model construction uses the unit of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L89-L98

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unit_of_span_eq {F : Type} [AddCommGroup F] [Module Ω F] {x : Cpt ξ} {a : F} (ha : a ≠ 0) {α α' : Ω}
    (h : Submodule.span (regAt ξ x) {α • a} = Submodule.span (regAt ξ x) {α' • a}) :
    ∃ u : regAt ξ x, α = u * α' := by sorry
