-- Prove2me | Theorems.hex_bc.hex_b6.Thm_GlobalTheory_UltrametricLineBounds_mul_le
-- name    : GlobalTheory.UltrametricLineBounds.mul_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:29.114096+00:00
-- url     : https://prove2.me/theorems/bcb66832-277e-4572-95b6-d138ab7c98a9
-- title:
--   Ultrametric Line Bounds: mul le
-- statement:
--   The Ultrametric Line Bounds construction uses the mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAddOfLt.lean#L23-L25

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

theorem GlobalTheory.UltrametricLineBounds.mul_le {a b : K} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) : ‖a * b‖ ≤ r * s := by sorry
