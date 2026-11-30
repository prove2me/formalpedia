-- Prove2me | Theorems.hex_aa.hex_db.Thm_GlobalTheory_UltrametricLineBounds_third_point
-- name    : GlobalTheory.UltrametricLineBounds.third_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:55:00.839587+00:00
-- url     : https://prove2.me/theorems/aadb7bc8-9260-5b77-8c48-7fab82a1da2b
-- title:
--   Ultrametric Line Bounds: third point
-- statement:
--   The Ultrametric Line Bounds construction uses the third point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L97-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L97-L184

import Mathlib
import Definitions.hex_89.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAddOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UltrametricLineBounds
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.UltrametricLineBounds.third_point {A B x₁ x₂ x₃ y₁ y₂ y₃ m n : K} {M : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hM : 1 < M) (hx₁ : M ≤ ‖x₁‖) (hx₂ : M ≤ ‖x₂‖) (hm0 : m ≠ 0)
    (l₁ : m * y₁ + n * x₁ = 1) (l₂ : m * y₂ + n * x₂ = 1) (l₃ : m * y₃ + n * x₃ = 1)
    (e₁ : (x₁ + x₂ + x₃) * m ^ 2 = n ^ 2)
    (e₂ : (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) * m ^ 2 = A * (m * m) + 2 * n)
    (e₃ : x₁ * x₂ * x₃ * m ^ 2 = 1 - B * (m * m))
    (hn : ‖n‖ ≤ M⁻¹) (hm : ‖m * m‖ ≤ M⁻¹) :
    M ≤ ‖x₃‖ ∧ ‖x₃ / (-y₃) - x₁ / y₁ - x₂ / y₂‖ ≤ M⁻¹ := by sorry
