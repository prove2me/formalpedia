-- Prove2me | Theorems.hex_d6.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_isNoetherianRing_chartRingQ_68a89ec3dfff
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_isNoetherianRing_chartRingQ_68a89ec3dfff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:43.130951+00:00
-- url     : https://prove2.me/theorems/d69bc911-a6f7-53c2-8081-e28226627497
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section is Noetherian Ring chart Ring Q 68a89ec3dfff: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Sectio
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section is Noetherian Ring chart Ring Q 68a89ec3dfff construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section is Noetherian Ring chart Ring Q 68a89ec3dfff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L36-L41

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_isNoetherianRing_chartRingQ_68a89ec3dfff (y : (Σ k, ι k) → Ω) (c' : ∀ k, ι k) :
    IsNoetherianRing (chartRingQ y c') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneRegularSection».«isNoetherianRing_chartRingQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_isNoetherianRing_chartRingQ_68a89ec3dfff
