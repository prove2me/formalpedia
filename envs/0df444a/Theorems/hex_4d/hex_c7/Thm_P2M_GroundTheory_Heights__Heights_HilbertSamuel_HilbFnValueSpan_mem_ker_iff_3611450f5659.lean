-- Prove2me | Theorems.hex_4d.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_mem_ker_iff_3611450f5659
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_mem_ker_iff_3611450f5659
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:21:58.462864+00:00
-- url     : https://prove2.me/theorems/4dc77dc2-3af2-5cf2-93d8-dc8dcbf6fa33
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span mem ker iff 3611450f5659: P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span mem ker iff 3611450f5659
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span mem ker iff 3611450f5659 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hilb Fn Value Span mem ker iff 3611450f5659 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbFnValueSpan.lean#L82-L94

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_mem_ker_iff_3611450f5659 (y : (Σ k, ι k) → Ω) {f : MvPolynomial (Σ k, ι k) ℚ} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) :
    f ∈ RingHom.ker (coneQ y) ↔ aeval y f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HilbFnValueSpan».«mem_ker_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_mem_ker_iff_3611450f5659
