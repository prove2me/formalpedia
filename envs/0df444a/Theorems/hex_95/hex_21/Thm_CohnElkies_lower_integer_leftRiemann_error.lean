-- Prove2me | Theorems.hex_95.hex_21.Thm_CohnElkies_lower_integer_leftRiemann_error
-- name    : CohnElkies.lower_integer_leftRiemann_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:53.711061+00:00
-- url     : https://prove2.me/theorems/95211498-c8b5-4e1b-9311-6fe4d211d9c5
-- title:
--   CohnElkies.lower_integer_leftRiemann_error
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

theorem CohnElkies.lower_integer_leftRiemann_error
    {T : ℝ} (hT : T ≠ 0) {k : ℕ} (hk : 0 < k) :
    0 ≤
        (k : ℝ) * (∫ x in (0 : ℝ)..1, lowerRiemannLog T x) -
          ∑ j ∈ Finset.range k,
            lowerRiemannLog T ((j : ℝ) / (k : ℝ)) ∧
      (k : ℝ) * (∫ x in (0 : ℝ)..1, lowerRiemannLog T x) -
          ∑ j ∈ Finset.range k,
            lowerRiemannLog T ((j : ℝ) / (k : ℝ)) ≤
        lowerRiemannLog T 1 - lowerRiemannLog T 0 := by sorry
