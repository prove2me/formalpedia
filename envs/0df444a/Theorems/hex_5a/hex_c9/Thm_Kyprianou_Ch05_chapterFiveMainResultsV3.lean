-- Prove2me | Theorems.hex_5a.hex_c9.Thm_Kyprianou_Ch05_chapterFiveMainResultsV3
-- name    : Kyprianou.Ch05.chapterFiveMainResultsV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:37:53.741537+00:00
-- url     : https://prove2.me/theorems/5ac95dc9-7cc6-50a8-b061-1b5dacec653a
-- title:
--   Chapter 5 cumulative goal: all source results and corrected exercise statements
-- statement:
--   Establish all 25 chapter milestones, with explicit local finiteness and finite-transform hypotheses for the Tauberian equivalences, the corrected defective renewal risk law with ordinary comparison limit, and the bivariate passage law under explicit joint Levy increments. All unchanged quantified chapter obligations are retained.
-- source:
--   Kyprianou (2006), Chapter 5, printed pp. 111–138 and solutions pp. 322–329; corrections per 27 November audit.

import Definitions.hex_86.hex_54.Def_Kyprianou_Ch05_ChapterCertificateGroupA
import Definitions.hex_6d.hex_6e.Def_Kyprianou_Ch05_ChapterCertificateGroupB
import Definitions.hex_4c.hex_1d.Def_Kyprianou_Ch05_ChapterCertificateGroupC
import Definitions.hex_49.hex_61.Def_Kyprianou_Ch05_ChapterCertificateGroupD
import Definitions.hex_80.hex_33.Def_Kyprianou_Ch05_ChapterCertificateGroupE
import Definitions.hex_ea.hex_26.Def_Kyprianou_Ch05_ChapterCertificateCorrectionsV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05
/-- Complete chapter certificate requiring every numbered result and exercise. -/
theorem chapterFiveMainResultsV3 :
    (∀ (F : Measure Real) [IsProbabilityMeasure F]
    (hSupport : F (Set.Iio (0 : Real)) = 0)
    (hFiniteMean : Integrable (fun x : Real => x) F)
    (hPositiveMean : 0 < ∫ x : Real, x ∂F),
    let mu := ∫ x : Real, x ∂F;
        let V := renewalMeasure F;
        ((NonLatticeMeasure F →
          ∀ y : Real, 0 < y →
            Tendsto
              (fun x : Real => (V (Set.Ioc x (x + y))).toReal)
              atTop (nhds (y / mu))) ∧
         (NonLatticeMeasure F →
          ∀ h : Real → Real, Measurable h → DirectlyRiemannIntegrable h →
            Tendsto
              (fun x : Real =>
                ∫ z in Set.Icc (0 : Real) x, h (x - z) ∂V)
              atTop
              (nhds ((∫ z in Set.Ici (0 : Real), h z ∂volume) / mu))) ∧
         (Tendsto
           (fun x : Real => (V (Set.Icc (0 : Real) x)).toReal / x)
           atTop (nhds (1 / mu))))) ∧
    certificate_5_2 ∧
    certificate_5_3 ∧
    certificate_5_4 ∧
    certificate_5_5 ∧
    certificate_5_6 ∧
    certificate_5_7 ∧
    certificate_5_8 ∧
    certificate_5_9 ∧
    certificate_5_10 ∧
    certificate_5_11 ∧
    certificate_5_13 ∧
    certificate_5_14V2 ∧
    certificate_5_15V2 ∧
    certificate_5_16 ∧
    certificate_5_17 ∧
    certificate_exercise_5_1 ∧
    certificate_exercise_5_2V2 ∧
    certificate_exercise_5_3 ∧
    certificate_exercise_5_4V2 ∧
    certificate_exercise_5_5 ∧
    certificate_exercise_5_6 ∧
    certificate_exercise_5_7 ∧
    certificate_exercise_5_8 ∧
    certificate_exercise_5_9 := by
  sorry

end Kyprianou.Ch05
