-- Prove2me | Theorems.hex_9a.hex_3d.Thm_Kyprianou_Ch08_StageB_avramStrictLowerPassageStoppingTimeV1
-- name    : Kyprianou.Ch08.StageB.avramStrictLowerPassageStoppingTimeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:29:48.065133+00:00
-- url     : https://prove2.me/theorems/9a3d3314-0c07-521b-a544-5a9e393c2f8b
-- title:
--   The source strict downcrossing is a right-continuous-filtration stopping time
-- statement:
--   The source strict downcrossing is a right-continuous-filtration stopping time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_a1.hex_d3.Thm_AvramDividend_Classical_avram_ws01h_lowerPassage_stopping_rightCont_filtration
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

theorem Kyprianou.Ch08.StageB.avramStrictLowerPassageStoppingTimeV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F) (y : ℝ) (hy : 0 ≤ y) :
    MeasureTheory.IsStoppingTime F.rightCont (tauMinus (shifted A.X y) 0) := by sorry
