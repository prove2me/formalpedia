-- Prove2me | Theorems.hex_93.hex_d2.Thm_GlobalTheory_DefDoubling_integral_tsum_eq
-- name    : GlobalTheory.DefDoubling.integral_tsum_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:35:49.032444+00:00
-- url     : https://prove2.me/theorems/93d2714e-8900-5ffe-aa86-3c7e0ea7ac07
-- title:
--   Def Doubling: integral tsum eq
-- statement:
--   The Def Doubling construction uses the integral tsum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L22-L33

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ]
  {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G}

theorem GlobalTheory.DefDoubling.integral_tsum_eq (h : IsFundamentalDomain Γ 𝓕 μ) {f : G → ℂ} (hf : Integrable f μ) :
    IntegrableOn (fun x => ∑' γ : Γ, f (γ * x)) 𝓕 μ ∧ ∫ x in 𝓕, ∑' γ : Γ, f (γ * x) ∂μ = ∫ x, f x ∂μ := by sorry
