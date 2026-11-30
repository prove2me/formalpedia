-- Prove2me | Theorems.hex_79.hex_9f.Thm_CohnElkies_lowerGammaBoundaryLog_dimension_log_tail
-- name    : CohnElkies.lowerGammaBoundaryLog_dimension_log_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:53.711061+00:00
-- url     : https://prove2.me/theorems/799f96ce-5955-49e1-8b2e-6bb34a31eb3c
-- title:
--   CohnElkies.lowerGammaBoundaryLog_dimension_log_tail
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
open Filter MeasureTheory Set
open scoped FourierTransform Interval RealInnerProductSpace Topology

theorem CohnElkies.lowerGammaBoundaryLog_dimension_log_tail
    {d : ℕ} (_hd : 0 < d) {R y : ℝ}
    (hR : 0 < R) (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2) R y ≤
      ((d : ℝ) / 2) * Real.log
        (2 * Real.pi * R ^ 2 / |y|) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |y| / 2)) := by sorry
