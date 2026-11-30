-- Prove2me | Theorems.hex_8c.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_add_1e3611b7b746
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_add_1e3611b7b746
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:43.223166+00:00
-- url     : https://prove2.me/theorems/8c6d5044-6360-5a85-8435-98a546350de0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist add 1e3611b7b746: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist add 1e3611b7b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist add 1e3611b7b746 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist add 1e3611b7b746 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L58-L65

import Mathlib
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_57.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneRegularSection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.HyperplaneRegularSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
omit [∀ k, Fintype (ι k)] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_add_1e3611b7b746 (y : (Σ k, ι k) → Ω) {c' : ∀ k, ι k} (hc' : ∀ k, y ⟨k, c' k⟩ ≠ 0) (a a' : K → ℤ) :
    twist y c' (a + a') = twist y c' a * twist y c' a' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneRegularSection».«twist_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_add_1e3611b7b746
