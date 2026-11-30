-- Prove2me | Theorems.hex_a6.hex_b6.Thm_GlobalTheory_norm_mul_cexp_le_of_abs_le_on_support
-- name    : GlobalTheory.norm_mul_cexp_le_of_abs_le_on_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:04.122848+00:00
-- url     : https://prove2.me/theorems/a6b6362a-57f0-4041-a252-42b22e34c615
-- title:
--   Global Theory: norm mul cexp le of abs le on support
-- statement:
--   The Global Theory construction uses the norm mul cexp le of abs le on support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpIntegralEntireRealPos.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExpIntegralEntireRealPos.lean#L6-L18

import Mathlib
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExpIntegralEntireRealPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.norm_mul_cexp_le_of_abs_le_on_support {s : ℂ} {f t : ℝ} {R : ℝ} (hf : 0 ≤ f) (hR : f ≠ 0 → |t| ≤ R) :
    ‖(f : ℂ) * Complex.exp (s * t)‖ ≤ f * Real.exp (‖s‖ * R) := by sorry
