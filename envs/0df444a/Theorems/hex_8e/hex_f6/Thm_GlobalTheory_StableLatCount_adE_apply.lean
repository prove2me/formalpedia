-- Prove2me | Theorems.hex_8e.hex_f6.Thm_GlobalTheory_StableLatCount_adE_apply
-- name    : GlobalTheory.StableLatCount.adE_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T14:28:11.419489+00:00
-- url     : https://prove2.me/theorems/8ef6e197-29b0-4db7-a1a1-8018bbd45057
-- title:
--   Stable Lat Count: ad E apply
-- statement:
--   The Stable Lat Count construction uses the ad E apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdEApply.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdEApply.lean#L20-L21

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_c3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdEApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StableLatCount

theorem GlobalTheory.StableLatCount.adE_apply (E : Type) [Field E] {A₁ A₂ : Type} [CommRing A₁] [CommRing A₂] [Algebra E A₁] [Algebra E A₂]
    (g₁ : A₁) (g₂ : A₂) (ψ : A₂ →ₗ[E] A₁) (x : A₂) : adE E g₁ g₂ ψ x = g₁ * ψ x - ψ (g₂ * x) := by sorry
