-- Prove2me | Theorems.hex_c0.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_coe_eqn_e49295ac72c7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_coe_eqn_e49295ac72c7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:22:51.393532+00:00
-- url     : https://prove2.me/theorems/c02de599-f07f-507f-8403-7aaca8611459
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section coe eqn e49295ac72c7: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section coe eqn e49295ac72c7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section coe eqn e49295ac72c7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section coe eqn e49295ac72c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L74-L77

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_coe_eqn_e49295ac72c7 (y : (Σ k, ι k) → Ω) (c c' : ∀ k, ι k) :
    (eqn y c c' : Ω) = (∏ k, y ⟨k, c k⟩) * twist y c' 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneRegularSection».«coe_eqn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_coe_eqn_e49295ac72c7
