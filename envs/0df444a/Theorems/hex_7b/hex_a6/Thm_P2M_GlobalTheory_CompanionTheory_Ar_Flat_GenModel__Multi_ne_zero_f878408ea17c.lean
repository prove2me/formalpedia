-- Prove2me | Theorems.hex_7b.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:06.353915+00:00
-- url     : https://prove2.me/theorems/7ba63b21-7a19-4dce-b46d-5a5f671bdec7
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Gen Model  Multi ne zero f878408ea17c: P2 M Global Theory Companion Theory Ar Flat Gen Model  Multi ne zero f878408ea17c
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Gen Model  Multi ne zero f878408ea17c construction uses the P2 M Global Theory Companion Theory Ar Flat Gen Model  Multi ne zero f878408ea17c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L150-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/UnitAtOfIsLineGenOn.lean#L150-L170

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c {r : ℕ} {e : Fin r → E} (h : LinearIndependent Ω e) :
    exteriorPower.ιMulti Ω r e ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«GenModel».«ιMulti_ne_zero» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c
