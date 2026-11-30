-- Prove2me | Theorems.hex_74.hex_c7.Thm_GlobalTheory_T_two_sided_size_function_pos_invariant_continuous
-- name    : GlobalTheory.T.two_sided_size_function_pos_invariant_continuous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:36:57.539787+00:00
-- url     : https://prove2.me/theorems/74c7f165-34b1-5d6a-8699-7a925c76e224
-- title:
--   T: two sided size function pos invariant continuous
-- statement:
--   The T construction uses the two sided size function pos invariant continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoSidedSizeFunctionPosInvariantContinuousStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TwoSidedSizeFunctionPosInvariantContinuousStatement.lean#L7-L8

import Mathlib
import Definitions.hex_13.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuous
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_36.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoSidedSizeFunctionPosInvariantContinuousStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.two_sided_size_function_pos_invariant_continuous : ∀ (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)), inWb k r z → 0 < Tz k r z → (∀ x ∈ GG k r, ∀ a, 0 < lA k r z x a) ∧ (∀ x ∈ GG k r, ∀ s ∈ Sset k r z, ∀ κ ∈ (GG k r ∩ (Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ : Set (Mat k r))), Sg2 k r z (s * x * κ) = Sg2 k r z x) ∧ ContinuousOn (Sg2 k r z) (GG k r) ∧ ∀ x, 1 ≤ Sg2 k r z x ∧ Sg k r z x ≤ Sg2 k r z x ∧ (∀ a, lA k r z x a ≤ Sg2 k r z x ∧ (lA k r z x a)⁻¹ ≤ Sg2 k r z x) ∧ (Sg2 k r z x = 1 ∨ ∃ a, Sg2 k r z x = max (lA k r z x a) (lA k r z x a)⁻¹) := by sorry
