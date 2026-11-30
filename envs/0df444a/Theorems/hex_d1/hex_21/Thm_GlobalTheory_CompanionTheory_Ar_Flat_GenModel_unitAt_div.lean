-- Prove2me | Theorems.hex_d1.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_unitAt_div
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unitAt_div
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:44:14.488975+00:00
-- url     : https://prove2.me/theorems/d1213520-8efe-4026-989e-491cfaf6b583
-- title:
--   Gen Model: unit At div
-- statement:
--   The Gen Model construction uses the unit At div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L116-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L116-L129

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unitAt_div {A B : Lat ξ E} {p q : ℕ} {a : ⋀[Ω]^p E} {b : ⋀[Ω]^q E} {x : Cpt ξ} {f f' : Ω}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : IsCoeffAt A B p q a b x f) (h' : IsCoeffAt A B p q a b x f') :
    unitAt ξ x (f / f') := by sorry
