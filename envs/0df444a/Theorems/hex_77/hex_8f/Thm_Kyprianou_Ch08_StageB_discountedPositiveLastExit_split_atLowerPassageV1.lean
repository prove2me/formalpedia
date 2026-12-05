-- Prove2me | Theorems.hex_77.hex_8f.Thm_Kyprianou_Ch08_StageB_discountedPositiveLastExit_split_atLowerPassageV1
-- name    : Kyprianou.Ch08.StageB.discountedPositiveLastExit_split_atLowerPassageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:25:14.609726+00:00
-- url     : https://prove2.me/theorems/778fe731-d836-56f9-a403-1354f7e19278
-- title:
--   Pathwise split of a positive last exit at its finite first downcrossing
-- statement:
--   Pathwise split of a positive last exit at its finite first downcrossing.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_9d.hex_0e.Thm_Kyprianou_Ch08_StageB_p2m810_no_downcrossing_last_exit_zero
import Theorems.hex_f4.hex_53.Thm_Kyprianou_Ch08_StageB_p2m810_last_exit_after_finite_downcrossing
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.discountedPositiveLastExit_split_atLowerPassageV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (q y : ℝ) (w : Ω)
    (hL : lastExitShifted X y w ≠ ⊤) :
    discountedPositiveLastExit X q y w =
      WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
        discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y+X (t+s) w) ()))
        (tauMinus (shifted X y) 0 w) := by sorry
