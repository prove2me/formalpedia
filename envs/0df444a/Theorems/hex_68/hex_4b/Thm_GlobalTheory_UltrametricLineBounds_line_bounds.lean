-- Prove2me | Theorems.hex_68.hex_4b.Thm_GlobalTheory_UltrametricLineBounds_line_bounds
-- name    : GlobalTheory.UltrametricLineBounds.line_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:54:54.411948+00:00
-- url     : https://prove2.me/theorems/684bc52d-77c4-5438-b990-6b157e3e35cf
-- title:
--   Ultrametric Line Bounds: line bounds
-- statement:
--   The Ultrametric Line Bounds construction uses the line bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L67-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L67-L95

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

theorem GlobalTheory.UltrametricLineBounds.line_bounds {A B z₁ z₂ w₁ w₂ : K} {s : ℝ} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hs : s < 1)
    (hz₁ : ‖z₁‖ ≤ s) (hz₂ : ‖z₂‖ ≤ s) (hw₁ : ‖w₁‖ ≤ s) (hw₂ : ‖w₂‖ ≤ s) :
    ∃ n : K, 1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂) ≠ 0 ∧
      n * (1 - A * (z₁ * (w₁ + w₂)) - B * (w₁ * w₁ + w₁ * w₂ + w₂ * w₂)) =
        z₁ * z₁ + z₁ * z₂ + z₂ * z₂ + A * (w₂ * w₂) ∧
      ‖n‖ ≤ s * s ∧ ‖w₁ - n * z₁‖ ≤ s := by sorry
