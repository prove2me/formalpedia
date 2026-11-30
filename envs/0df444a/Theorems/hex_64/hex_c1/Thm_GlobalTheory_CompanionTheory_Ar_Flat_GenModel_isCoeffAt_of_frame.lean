-- Prove2me | Theorems.hex_64.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_isCoeffAt_of_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.GenModel.isCoeffAt_of_frame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:22:12.772068+00:00
-- url     : https://prove2.me/theorems/64c10859-3251-5238-afba-63d51007e6eb
-- title:
--   Gen Model: is Coeff At of frame
-- statement:
--   The Gen Model construction uses the is Coeff At of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L81-L87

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.GenModel.isCoeffAt_of_frame {A B : Lat ξ E} {p q : ℕ} {e : Fin p → E} {g : Fin q → E} {x : Cpt ξ}
    (he : A.IsFrameAt e x) (hg : B.IsFrameAt g x) {s t : Ω} (hs : s ≠ 0) (ht : t ≠ 0) :
    IsCoeffAt A B p q (s • exteriorPower.ιMulti Ω p e) (t • exteriorPower.ιMulti Ω q g) x (s / t) := by sorry
