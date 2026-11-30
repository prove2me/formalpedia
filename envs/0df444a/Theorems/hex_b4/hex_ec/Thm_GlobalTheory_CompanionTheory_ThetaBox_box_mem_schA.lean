-- Prove2me | Theorems.hex_b4.hex_ec.Thm_GlobalTheory_CompanionTheory_ThetaBox_box_mem_schA
-- name    : GlobalTheory.CompanionTheory.ThetaBox.box_mem_schA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:24:55.870978+00:00
-- url     : https://prove2.me/theorems/b4ecb8ed-87c3-5a63-8fe7-fc9bcf17c432
-- title:
--   Theta Box: box mem sch A
-- statement:
--   The Theta Box construction uses the box mem sch A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean#L104-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/RemovableLogGrowthSingularity.lean#L104-L124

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

theorem GlobalTheory.CompanionTheory.ThetaBox.box_mem_schA {κ κ' : Type} [Fintype κ] [Fintype κ'] {φ₁ : (κ → AdeleRing (𝓞 F) F) → ℂ}
    {φ₂ : (κ' → AdeleRing (𝓞 F) F) → ℂ} (h₁ : φ₁ ∈ schA F κ) (h₂ : φ₂ ∈ schA F κ') :
    boxFun φ₁ φ₂ ∈ schA F (κ ⊕ κ') := by sorry
