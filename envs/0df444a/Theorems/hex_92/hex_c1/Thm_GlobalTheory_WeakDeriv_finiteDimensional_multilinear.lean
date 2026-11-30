-- Prove2me | Theorems.hex_92.hex_c1.Thm_GlobalTheory_WeakDeriv_finiteDimensional_multilinear
-- name    : GlobalTheory.WeakDeriv.finiteDimensional_multilinear
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:13:29.148532+00:00
-- url     : https://prove2.me/theorems/92c1b4fa-2d80-4b86-9940-dd814904ff6f
-- title:
--   Weak Deriv: finite Dimensional multilinear
-- statement:
--   The Weak Deriv construction uses the finite Dimensional multilinear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakContinuityDerivativeContinuous.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeakContinuityDerivativeContinuous.lean#L7-L15

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_44.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakContinuityDerivativeContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.WeakDeriv

theorem GlobalTheory.WeakDeriv.finiteDimensional_multilinear {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] (n : ℕ) :
    FiniteDimensional ℂ (ContinuousMultilinearMap ℝ (fun _ : Fin n => D) ℂ) := by sorry
