-- Prove2me | Theorems.hex_5f.hex_67.Thm_GlobalTheory_DefDoubling_measure_le_of_cover
-- name    : GlobalTheory.DefDoubling.measure_le_of_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:36:13.221595+00:00
-- url     : https://prove2.me/theorems/5f67bde0-8973-5d4e-b28b-d1b0c9dc03c1
-- title:
--   Def Doubling: measure le of cover
-- statement:
--   The Def Doubling construction uses the measure le of cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L163-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L163-L169

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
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

theorem GlobalTheory.DefDoubling.measure_le_of_cover {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ]
    {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {C : Set G}
    (hcov : ∀ x, ∃ γ : Γ, (γ : G) * x ∈ C) : μ 𝓕 ≤ μ C := by sorry
