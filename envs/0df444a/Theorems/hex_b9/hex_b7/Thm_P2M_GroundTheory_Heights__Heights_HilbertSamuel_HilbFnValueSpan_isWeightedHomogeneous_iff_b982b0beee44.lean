-- Prove2me | Theorems.hex_b9.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_isWeightedHomogeneous_iff_b982b0beee44
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_isWeightedHomogeneous_iff_b982b0beee44
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:16:44.483608+00:00
-- url     : https://prove2.me/theorems/b9b73899-96b3-4d82-abd3-8ecce9f559b6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span is Weighted Homogeneous iff b982b0beee44: P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span is Weighted Homoge
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span is Weighted Homogeneous iff b982b0beee44 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span is Weighted Homogeneous iff b982b0beee44 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L53-L60

import Mathlib
import Definitions.hex_90.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbFnValueSpan
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.HilbFnValueSpan
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_isWeightedHomogeneous_iff_b982b0beee44 {R : Type} [CommRing R] (f : MvPolynomial (Σ k, ι k) R) (a : K → ℕ) :
    IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a ↔ ∀ m ∈ f.support, ∀ k, ∑ i, m ⟨k, i⟩ = a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HilbFnValueSpan».«isWeightedHomogeneous_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_isWeightedHomogeneous_iff_b982b0beee44
