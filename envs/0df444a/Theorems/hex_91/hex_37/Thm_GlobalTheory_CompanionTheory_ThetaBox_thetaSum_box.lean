-- Prove2me | Theorems.hex_91.hex_37.Thm_GlobalTheory_CompanionTheory_ThetaBox_thetaSum_box
-- name    : GlobalTheory.CompanionTheory.ThetaBox.thetaSum_box
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:25:13.438265+00:00
-- url     : https://prove2.me/theorems/9137b0b9-bf26-5e12-9f61-f34133a5237f
-- title:
--   Theta Box: theta Sum box
-- statement:
--   The Theta Box construction uses the theta Sum box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean#L126-L133

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_64.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RemovableLogGrowthSingularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct ContDiff Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBox
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.ThetaBox.thetaSum_box {κ κ' : Type} [Fintype κ] [Fintype κ'] {φ₁ : (κ → AdeleRing (𝓞 F) F) → ℂ}
    {φ₂ : (κ' → AdeleRing (𝓞 F) F) → ℂ} (h₁ : φ₁ ∈ schA F κ) (h₂ : φ₂ ∈ schA F κ') :
    thetaSum F (boxFun φ₁ φ₂) = thetaSum F φ₁ * thetaSum F φ₂ := by sorry
