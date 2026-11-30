-- Prove2me | Theorems.hex_4c.hex_a4.Thm_GlobalTheory_T_exists_pth_power_scale_thin_shell
-- name    : GlobalTheory.T.exists_pth_power_scale_thin_shell
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:21:41.167587+00:00
-- url     : https://prove2.me/theorems/4ca436e7-dba0-5aff-9986-fcbc0babddfe
-- title:
--   T: exists pth power scale thin shell
-- statement:
--   The T construction uses the exists pth power scale thin shell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPthPowerScaleThinShellStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPthPowerScaleThinShellStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShell
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pth_power_scale_thin_shell : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 → ∀ r : ℝ≥0, r < 1 → ∀ x : L, x ≠ 0 → ∃ d ∈ F, d ≠ 0 ∧ r < v (x * d ^ p) ∧ v (x * d ^ p) ≤ 1 := by sorry
