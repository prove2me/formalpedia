-- Prove2me | Theorems.hex_ae.hex_bd.Thm_Kyprianou_Ch08_StageB_impulse_first_cycle_failure_exact
-- name    : Kyprianou.Ch08.StageB.impulse_first_cycle_failure_exact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:25:05.727492+00:00
-- url     : https://prove2.me/theorems/aebdc041-7219-56e6-9cdf-c55407aaaadf
-- title:
--   A lower first exit is the actual first-stage impulse ruin
-- statement:
--   If the unreflected initial reserve exits below zero before the first dividend record, the actual impulse reserve ruins at the same time and pays the corresponding tilted lower reward.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.impulse_first_cycle_failure_exact {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (q θ x a d : ℝ) (hd : 0 < d)
    (h : tauMinus (shifted X (a - x)) 0 w < tauPlus X (x + d) w) :
    supImpulseRuin X x a d w = tauMinus (shifted X (a - x)) 0 w ∧
    supImpulsePayoff X q θ x a d w =
      Real.exp (-θ * a) * strictDownTiltedCyclePayoff X q θ (a - x) (a + d) w := by sorry
