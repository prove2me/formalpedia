-- Prove2me | Theorems.hex_4a.hex_f6.Thm_CohnElkies_tendsto_saddleEulerHarmonicCorrection
-- name    : CohnElkies.tendsto_saddleEulerHarmonicCorrection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:58.09238+00:00
-- url     : https://prove2.me/theorems/4af66b8a-e50c-4950-b5e5-4abe1ff75928
-- title:
--   CohnElkies.tendsto_saddleEulerHarmonicCorrection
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

theorem CohnElkies.tendsto_saddleEulerHarmonicCorrection
    {m : ℝ} (hm : 0 < m) :
    Tendsto
      (fun n : ℕ =>
        Real.log (n : ℝ) -
          ∑ k ∈ Finset.range (n + 1),
            (m + (k : ℝ))⁻¹)
      atTop (𝓝 (saddleDigamma m)) := by sorry
