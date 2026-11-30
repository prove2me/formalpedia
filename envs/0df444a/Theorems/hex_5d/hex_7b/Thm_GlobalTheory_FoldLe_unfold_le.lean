-- Prove2me | Theorems.hex_5d.hex_7b.Thm_GlobalTheory_FoldLe_unfold_le
-- name    : GlobalTheory.FoldLe.unfold_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:36:53.18482+00:00
-- url     : https://prove2.me/theorems/5d7b90b6-52a0-45a9-8e2d-8a46f871e6a4
-- title:
--   Fold Le: unfold le
-- statement:
--   The Fold Le construction uses the unfold le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L57-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L57-L73

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe

theorem GlobalTheory.FoldLe.unfold_le {G₁ : Type} [Group G₁] [MeasurableSpace G₁] (ν : Measure G₁) (Γ : Subgroup G₁)
    [Countable Γ] (hmul : ∀ g : G₁, Measurable (g * ·)) [ν.IsMulLeftInvariant] (dom : Set G₁)
    (hdom : IsFundamentalDomain Γ dom ν) (P H : G₁ → ℝ≥0∞) (hH : ∀ γ ∈ Γ, ∀ g, H (γ * g) = H g)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hP : ∀ᵐ g ∂ν.restrict dom, ∑' γ : Γ, P ((γ : G₁) * g) ≤ C) :
    ∫⁻ g, P g * H g ∂ν ≤ C * ∫⁻ g in dom, H g ∂ν := by sorry
