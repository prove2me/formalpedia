-- Prove2me | Theorems.hex_64.hex_aa.Thm_CohnElkies_tendsto_saddleSourceSecondBranchLocalTailMajorant
-- name    : CohnElkies.tendsto_saddleSourceSecondBranchLocalTailMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:00.023852+00:00
-- url     : https://prove2.me/theorems/64aa726a-5a84-42f7-8d79-d707eab2e174
-- title:
--   CohnElkies.tendsto_saddleSourceSecondBranchLocalTailMajorant
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem CohnElkies.tendsto_saddleSourceSecondBranchLocalTailMajorant :
    Tendsto
      (fun ℓ : ℝ =>
        2 * Real.sqrt (400 * Real.exp 1 * Real.pi) *
          Real.exp
            (-(ℓ ^ (1 / 6 : ℝ) /
              (400 * Real.exp 1))))
      atTop (𝓝 (0 : ℝ)) := by sorry
