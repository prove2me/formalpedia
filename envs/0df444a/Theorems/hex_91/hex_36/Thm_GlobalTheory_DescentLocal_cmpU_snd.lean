-- Prove2me | Theorems.hex_91.hex_36.Thm_GlobalTheory_DescentLocal_cmpU_snd
-- name    : GlobalTheory.DescentLocal.cmpU_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:54:07.331541+00:00
-- url     : https://prove2.me/theorems/913670ba-3c23-44a1-84d6-2b2c0135b7d5
-- title:
--   Descent Local: cmp U snd
-- statement:
--   The Descent Local construction uses the cmp U snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean#L56-L57

import Mathlib
import Definitions.hex_7b.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BcDatumNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
open GlobalTheory GlobalTheory.DescentLocal
variable {X U Y X₁ X₂ X₃ : Scheme.{0}} (u : U ⟶ X) (p : Y ⟶ U) {j₁ : X₁ ⟶ X} {j₂ : X₂ ⟶ X}
  {j₃ : X₃ ⟶ X}

theorem GlobalTheory.DescentLocal.cmpU_snd (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) :
    cmpU u k hk ≫ pullback.snd u j₂ = pullback.snd u j₁ ≫ k := by sorry
