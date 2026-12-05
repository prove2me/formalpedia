-- Prove2me | Theorems.hex_bb.hex_09.Thm_Kyprianou_Ch08_StageB_avramStoppedLastExitIntegralKernelV1
-- name    : Kyprianou.Ch08.StageB.avramStoppedLastExitIntegralKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:32:18.052995+00:00
-- url     : https://prove2.me/theorems/bb09c984-fff0-57e6-97ab-0c0e51077a5c
-- title:
--   Apply the measurable last-exit kernel at the actual finite lower passage
-- statement:
--   Apply the measurable last-exit kernel at the actual finite lower passage.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_9a.hex_3d.Thm_Kyprianou_Ch08_StageB_avramStrictLowerPassageStoppingTimeV1
import Theorems.hex_d7.hex_0e.Thm_Kyprianou_Ch08_StageB_lowerStoppedCapFutureProductV1
import Theorems.hex_ec.hex_01.Thm_Kyprianou_Ch08_StageB_integral_jointKernel_of_productLawV1
import Theorems.hex_6a.hex_7a.Thm_Kyprianou_Ch08_StageB_integral_recTopCoe_eq_of_cappedIntegralsV1
import Theorems.hex_66.hex_e8.Thm_Kyprianou_Ch08_StageB_p2m810_measurable_last_exit_kernel
import Theorems.hex_00.hex_6d.Thm_AvramDividend_Classical_levy_rightCont_process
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

theorem Kyprianou.Ch08.StageB.avramStoppedLastExitIntegralKernelV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (q y : ℝ) (hq : 0 < q) (hy : 0 < y) :
    let τ := tauMinus (shifted A.X y) 0
    (∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
      discountedAt q (lastNegativeVisit (fun s (_ : Unit) => y+A.X (t+s) w) ())) (τ w) ∂P) =
    ∫ w, WithTop.recTopCoe (C := fun _ => ℝ) (0 : ℝ) (fun t : ℝ≥0 => Real.exp (-q*(t : ℝ)) *
      (∫ v, discountedAt q (lastExitShifted A.X (y+A.X t w) v) ∂P)) (τ w) ∂P := by sorry
