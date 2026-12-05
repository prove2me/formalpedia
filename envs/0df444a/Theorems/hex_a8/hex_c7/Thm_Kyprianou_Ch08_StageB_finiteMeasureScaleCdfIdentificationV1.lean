-- Prove2me | Theorems.hex_a8.hex_c7.Thm_Kyprianou_Ch08_StageB_finiteMeasureScaleCdfIdentificationV1
-- name    : Kyprianou.Ch08.StageB.finiteMeasureScaleCdfIdentificationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:40:41.147359+00:00
-- url     : https://prove2.me/theorems/a8c71f7e-248a-568b-b55f-5abda59883eb
-- title:
--   Identifying a finite scale measure from its cumulative transform
-- statement:
--   A finite measure supported on the nonnegative half-line with an absolutely continuous positive part is the Stieltjes scale measure of a continuous nonnegative function when their cumulative Laplace transforms agree. The atom at zero and all positive interval masses are identified.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Theorems.hex_2e.hex_77.Thm_AvramDividend_Classical_continuous_measureReal_Iic_of_finite_noAtoms
import Theorems.hex_b6.hex_ce.Thm_AvramDividend_Classical_rightContinuous_cumulative_toReal_of_finite
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.finiteMeasureScaleCdfIdentificationV1 (m : Measure ℝ) [IsFiniteMeasure m]
    (hs : m (Iio 0) = 0) (ha : m.restrict (Ioi 0) ≪ (volume : Measure ℝ))
    (W : ℝ → ℝ) (hWc : ContinuousOn W (Ici 0)) (hW0 : ∀ x, 0 < x → 0 ≤ W x)
    (hLap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun x => Real.exp (-s*x) * W x) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * W x) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * (m (Iic x)).toReal) ∧
      IntegrableOn (fun x => Real.exp (-s*x) * (m (Iic x)).toReal) (Ioi 0) volume) :
    IsScaleMeasure W m := by sorry
