-- Prove2me | Theorems.hex_9d.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_FlagModel_zpow_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.FlagModel.zpow_ratio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:36:08.306852+00:00
-- url     : https://prove2.me/theorems/9de555b9-2f8e-4ac3-b302-db327ec7cb5c
-- title:
--   Flag Model: zpow ratio
-- statement:
--   The Flag Model construction uses the zpow ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsGenericFlagSelf.lean#L98-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/NotIsGenericFlagSelf.lean#L98-L120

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

theorem GlobalTheory.CompanionTheory.Ar.FlagModel.zpow_ratio (Λ : Lat ξ Ω) (p : Cpt ξ) (s t : Ω) (hs : Λ.IsGenAt p s) (ht : Λ.IsGenAt p t) (n : ℤ) :
    (t / s) ^ n ∈ regAt ξ p := by sorry
