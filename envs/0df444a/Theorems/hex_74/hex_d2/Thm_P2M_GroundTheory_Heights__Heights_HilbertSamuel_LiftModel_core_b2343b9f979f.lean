-- Prove2me | Theorems.hex_74.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_core_b2343b9f979f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_core_b2343b9f979f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:29.153512+00:00
-- url     : https://prove2.me/theorems/74d2de8e-f609-483e-a98d-0e2ca5427ce9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model core b2343b9f979f: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model core b2343b9f979f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model core b2343b9f979f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model core b2343b9f979f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L144-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L144-L198

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_core_b2343b9f979f {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)
    (N : K → ℤ) (B : ∀ r : ℕ, (Fin r → Ω) → Prop) {q₁ m t₁ : ℕ} (hq₁ : 1 ≤ q₁) (hm : 1 ≤ m)
    (h₁ : ∀ t : ℕ, t₁ ≤ t → ∃ (r : ℕ) (x' : Fin r → Ω), (∀ j, x' j ∈ chartLat y ((t * q₁) • N) 1) ∧
      ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ (e : ℕ) (u : Fin r → Ω), (∀ j, u j ∈ chartRingZ y c) ∧
        ∑ j, u j * (x' j * ∏ k, y ⟨k, c k⟩ ^ (-((t * q₁) • N) k)) = (m : Ω) ^ e)
    (qP tP : ℕ → ℕ) (hqP : ∀ p ∈ m.primeFactors, 1 ≤ qP p)
    (hP : ∀ p ∈ m.primeFactors, ∀ t : ℕ, tP p ≤ t → ∃ (r : ℕ) (x' : Fin r → Ω),
      (∀ j, x' j ∈ chartLat y ((t * qP p) • N) 1) ∧
      ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ (u : Fin r → Ω) (v : Ω), (∀ j, u j ∈ chartRingZ y c) ∧
        v ∈ chartRingZ y c ∧ ∑ j, u j * (x' j * ∏ k, y ⟨k, c k⟩ ^ (-((t * qP p) • N) k)) + p * v = 1)
    {q₃ t₃ : ℕ} (hq₃ : 1 ≤ q₃)
    (h₃ : ∀ t : ℕ, t₃ ≤ t → ∃ (r : ℕ) (x' : Fin r → Ω), (∀ j, x' j ∈ chartLat y ((t * q₃) • N) 1) ∧ B r x') :
    ∃ (a : ℕ) (F : Finset Ω), 1 ≤ a ∧ (∀ f ∈ F, f ∈ chartLat y (a • N) 1) ∧
      KH.GeneratesOn y (a • N) (fun f : F => (f : Ω)) ∧ ∃ (r : ℕ) (x₃ : Fin r → Ω), (∀ j, x₃ j ∈ F) ∧ B r x₃ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«core» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_core_b2343b9f979f
