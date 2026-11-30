-- Prove2me | Theorems.hex_86.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_FlagModel_isGenericFlag_plane
-- name    : GlobalTheory.CompanionTheory.Ar.FlagModel.isGenericFlag_plane
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:47:16.451788+00:00
-- url     : https://prove2.me/theorems/861f3091-b0b2-4b65-b176-976798333a25
-- title:
--   Flag Model: is Generic Flag plane
-- statement:
--   The Flag Model construction uses the is Generic Flag plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsGenericFlagSelf.lean#L147-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsGenericFlagSelf.lean#L147-L197

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.FlagModel.isGenericFlag_plane :
    IsGenericFlag (Ω := Ω) (Ω' := RatFunc Ω) (jPlane Ω) (S := Unit) (r := fun _ => 2) (fun _ => ⊤)
      (fun _ => ![![1, RatFunc.X], ![0, 1]]) 1 := by sorry
