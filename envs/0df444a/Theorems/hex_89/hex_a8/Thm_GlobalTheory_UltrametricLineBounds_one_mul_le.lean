-- Prove2me | Theorems.hex_89.hex_a8.Thm_GlobalTheory_UltrametricLineBounds_one_mul_le
-- name    : GlobalTheory.UltrametricLineBounds.one_mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:31.886309+00:00
-- url     : https://prove2.me/theorems/89a88333-ac24-4d5d-9785-6de7575e9ee1
-- title:
--   Ultrametric Line Bounds: one mul le
-- statement:
--   The Ultrametric Line Bounds construction uses the one mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L28-L29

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
omit [IsUltrametricDist K]

theorem GlobalTheory.UltrametricLineBounds.one_mul_le {a b : K} {s : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ s) : ‖a * b‖ ≤ s := by sorry
