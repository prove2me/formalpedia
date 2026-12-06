-- Prove2me | Theorems.hex_93.hex_97.Thm_Kyprianou_Ch09_stageC_completeChapterNineMeasurableClocksAndSaddleV3
-- name    : Kyprianou.Ch09.stageC_completeChapterNineMeasurableClocksAndSaddleV3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-05T19:30:15.325513+00:00
-- url     : https://prove2.me/theorems/9397c245-52ac-5535-a6a4-5295ea083572
-- title:
--   Chapter 9 cumulative goal with corrected clocks and saddle verification
-- statement:
--   Retain all 22 milestones and sixteen whole chapter results and exercises. Independent exponential clocks are measurable as in the book. Lemma 9.13 keeps the finite gain, ties and both saddle inequalities, supplying an actual integrable bound and compatible terminal values for optional sampling. No payoff convention changes for Theorem 9.14.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib
import Definitions.hex_a4.hex_ad.Def_Kyprianou_Ch09_SourceCertificates
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
import Definitions.hex_cc.hex_06.Def_Kyprianou_Ch09_GameVerificationCorrected
set_option autoImplicit false

namespace Kyprianou.Ch09

universe v

theorem stageC_completeChapterNineMeasurableClocksAndSaddleV3 :
    certificate_result_9_1 ∧
    mckeanValueAndThresholdV2 ∧
    spectrallyNegativeMckeanScaleV2 ∧
    mckeanContinuousSmoothFitV2 ∧
    novikovShiryaevOptimalStoppingV2 ∧
    certificate_result_9_7 ∧
    certificate_result_9_8_corrected.{v} ∧
    certificate_result_9_9 ∧
    certificate_result_9_10 ∧
    certificate_result_9_11 ∧
    certificate_result_9_12 ∧
    gameSaddleVerificationV2 ∧
    certificate_result_9_14 ∧
    certificate_result_9_15 ∧
    exercise9_1V2 ∧
    certificate_exercise_9_2 := by
  sorry

end Kyprianou.Ch09
