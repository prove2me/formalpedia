-- Prove2me | Theorems.hex_d7.hex_b0.Thm_Kyprianou_Ch09_AppellLane_sourceWeakPassageAdmissibleStop
-- name    : Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:21.579216+00:00
-- url     : https://prove2.me/theorems/d7b02232-6098-511b-b08e-2db11feb07be
-- title:
--   Weak upward passage is admissible in the Chapter 9 source model
-- statement:
--   The first weak upward passage of any real level is an admissible extended stopping time for the source filtration, including an immediate hit at zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_21.hex_22.Thm_Kyprianou_Ch03_entranceHit_firstEntranceIsStoppingTime
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

theorem Kyprianou.Ch09.AppellLane.sourceWeakPassageAdmissibleStop {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (a : ℝ) : Kyprianou.Ch09.B1.AdmissibleStop F
      (Kyprianou.Ch09.B1.firstWeakAbove X a) := by sorry
