-- Prove2me | Theorems.hex_b8.hex_fe.Thm_CohnElkies_normalizedRadialMellinStrip_uniform_bound
-- name    : CohnElkies.normalizedRadialMellinStrip_uniform_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:51.566518+00:00
-- url     : https://prove2.me/theorems/b8fec815-53bc-44c2-baba-39e66874cfdb
-- title:
--   CohnElkies.normalizedRadialMellinStrip_uniform_bound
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
open Asymptotics Filter Function MeasureTheory Metric Set
open scoped FourierTransform SchwartzMap Topology

theorem CohnElkies.normalizedRadialMellinStrip_uniform_bound {d : ℕ}
    (hd : 0 < d) (f : TestFunction d) (hf : IsRadial f)
    (hzero : f (0 : Euclidean d) = 0) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : ℂ,
        -((d : ℝ) / 2) ≤ z.im →
        z.im ≤ (d : ℝ) / 2 →
          ‖normalizedRadialMellinStrip hd f R z‖ ≤ C := by sorry
