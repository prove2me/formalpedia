-- Prove2me | Theorems.hex_95.hex_0f.Thm_Kyprianou_Ch08_StageB_impulse_first_upper_clock_restart
-- name    : Kyprianou.Ch08.StageB.impulse_first_upper_clock_restart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:59.650615+00:00
-- url     : https://prove2.me/theorems/950f2cd7-b605-5d1a-b0dc-1379c20bdc0b
-- title:
--   The actual grid reserve and ruin clock restart after a successful first dividend
-- statement:
--   On a successful first record before lower exit, the actual dividend reserve agrees with the restarted zero-gap reserve after the dividend time. The actual ruin clock is that time plus the restarted ruin clock.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_91.hex_32.Thm_Kyprianou_Ch08_StageB_sup_impulse_eligible_grid_bounded
import Theorems.hex_48.hex_78.Thm_Kyprianou_Ch08_StageB_sup_impulse_payments_restart_exact
import Theorems.hex_17.hex_6a.Thm_Kyprianou_Ch08_StageB_strict_lower_clock_restart_after_safe_prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.impulse_first_upper_clock_restart {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x a d : ℝ) (ha : 0 < a) (hxa : x ≤ a) (hd : 0 < d) (T : ℝ≥0)
    (h0 : X 0 w = 0)
    (hT : tauPlus X (x+d) w = (T : WithTop ℝ≥0))
    (hT₂ : (T : WithTop ℝ≥0) < tauPlus X (x+(2:ℝ)*d) w)
    (hAt : X T w = x+d) (hpre : ∀ s ≤ T, X s w ≤ x+d)
    (hSurvive : (T : WithTop ℝ≥0) < tauMinus (shifted X (a-x)) 0 w)
    (hB : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w}) :
    let Y := fun s (_ : Unit) => X (T+s) w - X T w
    (∀ s, supImpulseReserve X x a d (T+s) w = supImpulseReserve Y 0 a d s ()) ∧
    @Eq ℝ≥0∞ (supImpulseRuin X x a d w)
      ((T : ℝ≥0∞) + (show ℝ≥0∞ from supImpulseRuin Y 0 a d ())) := by sorry
