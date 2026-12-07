-- Prove2me | Theorems.hex_55.hex_b1.Thm_GlobalTheory_SemiUnfold_isFundamentalDomain_iUnion
-- name    : GlobalTheory.SemiUnfold.isFundamentalDomain_iUnion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:50:59.854587+00:00
-- url     : https://prove2.me/theorems/55b18b3c-0bd3-5b9d-ad83-2a299464fa55
-- title:
--   Semi Unfold: is Fundamental Domain i Union
-- statement:
--   The Semi Unfold construction uses the is Fundamental Domain i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L11-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/SemiUnfold.lean#L11-L33

import Mathlib
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd GlobalTheory.SemiMean
open scoped Pointwise ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiUnfold

theorem GlobalTheory.SemiUnfold.isFundamentalDomain_iUnion {P ι : Type} [Group P] [MeasurableSpace P] [MeasurableMul P] [Countable ι]
    (μ : Measure P) [μ.IsMulLeftInvariant] (Γ₀ Γ : Subgroup P) [Countable Γ] (hle : Γ₀ ≤ Γ) (r : ι → Γ)
    (hsurj : ∀ γ ∈ Γ, ∃ δ ∈ Γ₀, ∃ i, γ = δ * r i)
    (hinj : ∀ δ ∈ Γ₀, ∀ δ' ∈ Γ₀, ∀ i j, δ * r i = δ' * r j → δ = δ' ∧ i = j)
    (𝓕 : Set P) (h : IsFundamentalDomain Γ 𝓕 μ) : IsFundamentalDomain Γ₀ (⋃ i, r i • 𝓕) μ := by sorry
