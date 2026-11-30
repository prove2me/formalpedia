-- Prove2me | Theorems.hex_4e.hex_14.Thm_CohnElkies_complexDigamma_continuousOn_positiveHalfPlane
-- name    : CohnElkies.complexDigamma_continuousOn_positiveHalfPlane
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:57:00.023852+00:00
-- url     : https://prove2.me/theorems/4e1490cc-3f38-4c48-a0f7-6f5a6c05a08a
-- title:
--   CohnElkies.complexDigamma_continuousOn_positiveHalfPlane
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
open scoped Topology BigOperators

theorem CohnElkies.complexDigamma_continuousOn_positiveHalfPlane :
    ContinuousOn Complex.digamma
      {z : ℂ | 0 < z.re} := by sorry
