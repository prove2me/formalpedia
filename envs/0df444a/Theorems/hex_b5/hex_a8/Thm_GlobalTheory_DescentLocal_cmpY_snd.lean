-- Prove2me | Theorems.hex_b5.hex_a8.Thm_GlobalTheory_DescentLocal_cmpY_snd
-- name    : GlobalTheory.DescentLocal.cmpY_snd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:54:12.16239+00:00
-- url     : https://prove2.me/theorems/b5a89c31-9e12-4e6a-9665-ebb50fcbc764
-- title:
--   Descent Local: cmp Y snd
-- statement:
--   The Descent Local construction uses the cmp Y snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BcDatumNatural.lean#L70-L73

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

theorem GlobalTheory.DescentLocal.cmpY_snd (k : X₁ ⟶ X₂) (hk : k ≫ j₂ = j₁) :
    cmpY u p k hk ≫ pullback.snd p (pullback.fst u j₂) =
      pullback.snd p (pullback.fst u j₁) ≫ cmpU u k hk := by sorry
