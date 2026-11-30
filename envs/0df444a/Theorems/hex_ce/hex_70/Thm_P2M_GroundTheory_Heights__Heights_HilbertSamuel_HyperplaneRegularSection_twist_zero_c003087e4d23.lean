-- Prove2me | Theorems.hex_ce.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_zero_c003087e4d23
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_zero_c003087e4d23
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:38.95013+00:00
-- url     : https://prove2.me/theorems/ce702a36-0528-51ea-8f65-ce4ae2b6c4ea
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist zero c003087e4d23: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist zero c003087e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist zero c003087e4d23 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section twist zero c003087e4d23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L69-L70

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_zero_c003087e4d23 (y : (Σ k, ι k) → Ω) (c' : ∀ k, ι k) : twist y c' 0 = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneRegularSection».«twist_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_twist_zero_c003087e4d23
