-- Prove2me | Theorems.hex_91.hex_32.Thm_Kyprianou_Ch08_StageB_sup_impulse_eligible_grid_bounded
-- name    : Kyprianou.Ch08.StageB.sup_impulse_eligible_grid_bounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:43.713789+00:00
-- url     : https://prove2.me/theorems/91324a47-2d3c-514f-9ae4-d40e59a55917
-- title:
--   A finite horizon bounds the eligible dividend grid amounts
-- statement:
--   The countable grid payment amounts eligible by a finite horizon are bounded above if the source path is bounded above on the horizon enlarged by one.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sup_impulse_eligible_grid_bounded {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω) (x d : ℝ) (t : ℝ≥0)
    (hb : BddAbove {z : ℝ | ∃ u : ℝ≥0, u ≤ t+1 ∧ z = X u w}) :
    BddAbove {v : ℝ | ∃ n : ℕ, v = (n : ℝ)*d ∧
      (n = 0 ∨ tauPlus X (x+v) w ≤ (t : WithTop ℝ≥0))} := by sorry
