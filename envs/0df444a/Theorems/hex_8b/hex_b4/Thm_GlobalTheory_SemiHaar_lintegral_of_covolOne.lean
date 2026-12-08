-- Prove2me | Theorems.hex_8b.hex_b4.Thm_GlobalTheory_SemiHaar_lintegral_of_covolOne
-- name    : GlobalTheory.SemiHaar.lintegral_of_covolOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T20:53:47.219615+00:00
-- url     : https://prove2.me/theorems/8bb4102b-0ee3-5446-95a3-0994fcc2a6a3
-- title:
--   Semi Haar: lintegral of covol One
-- statement:
--   The Semi Haar construction uses the lintegral of covol One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L400-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSemiMeasOfCovolOne.lean#L400-L413

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  (N : Subgroup G) (s : H →* G) (hN : IsClosed (N : Set G)) (hs : Continuous s)
  (hnorm : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
include hN hs hnorm

theorem GlobalTheory.SemiHaar.lintegral_of_covolOne (R : Subgroup G) (hR : N ⊔ s.range = R)
    (hp : ∃ p : R → H, Continuous p ∧ ∀ (h : H) (n : N) (hm : n.1 * s h ∈ R), p ⟨n.1 * s h, hm⟩ = h)
    (Γ : Subgroup G) [Countable Γ] (Λ : Subgroup H) [Countable Λ]
    (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ Λ) (μ : Measure H) [μ.IsHaarMeasure] {𝓕 : Set H}
    (h𝓕 : IsFundamentalDomain Λ 𝓕 μ) (h𝓕1 : μ 𝓕 = 1) (ν : Measure N) [ν.IsHaarMeasure] {𝓝 : Set N}
    (h𝓝 : IsFundamentalDomain (Γ.subgroupOf N) 𝓝 ν) (h𝓝1 : ν 𝓝 = 1) (κ : Measure R)
    [κ.IsHaarMeasure] {𝓡 : Set R} (h𝓡 : IsFundamentalDomain (Γ.subgroupOf R) 𝓡 κ)
    (h𝓡1 : κ 𝓡 = 1) (F : G → ℝ≥0∞) (hF : Measurable F) : ∫⁻ r : R, F r ∂κ = ∫⁻ h, ∫⁻ n, F (n.1 * s h) ∂ν ∂μ := by sorry
