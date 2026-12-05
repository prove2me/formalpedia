-- Prove2me | Theorems.hex_b4.hex_b3.Thm_Kyprianou_Ch08_StageB_two_sided_terminal_exits_split
-- name    : Kyprianou.Ch08.StageB.two_sided_terminal_exits_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:22.053313+00:00
-- url     : https://prove2.me/theorems/b4b37b02-25b4-5261-9ced-fe57bacfa8ac
-- title:
--   Split the actual two-sided exponential terminal reward by its exit side
-- statement:
--   For an all-path spectrally negative process, the actual strict two-sided terminal exponential is the lower-exit reward plus the upper-first time discount multiplied by the exponential at the upper boundary.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_5c.hex_78.Thm_Kyprianou_Ch08_StageB_source_cycle_clocks_agree_avram
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_a9.hex_c8.Thm_AvramDividend_Classical_chat03_official_strict_passage_no_finite_ties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.two_sided_terminal_exits_split {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (A : SpectrallyNegativeLevy P F)
    (q θ r b : ℝ) (hr : 0 ≤ r) (hrb : r ≤ b) (hb : 0 < b) (w : Ω) :
    let Y := shifted A.X r
    let U := tauPlus Y b w
    let L := tauMinus Y 0 w
    let T : ℝ≥0∞ := min L U
    (if T = ⊤ then 0 else Real.exp (-q * (T.toNNReal : ℝ) + θ * Y T.toNNReal w)) =
      strictDownTiltedCyclePayoff A.X q θ r b w +
        Real.exp (θ*b) * strictUpperCycleDiscount A.X q r b w := by sorry
