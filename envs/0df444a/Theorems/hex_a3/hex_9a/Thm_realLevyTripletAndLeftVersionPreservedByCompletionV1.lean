-- Prove2me | Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
-- name    : realLevyTripletAndLeftVersionPreservedByCompletionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:10:40.21422+00:00
-- url     : https://prove2.me/theorems/a39ade82-9591-5c19-90d4-d914f4a07c3e
-- title:
--   Completion preserves a real Lévy law, triplet and left-limit version
-- statement:
--   The real Lévy law, its prescribed Lévy–Khintchine triplet, and an almost-sure left-limit version all pass unchanged to the completed sample space.
-- source:
--   Kyprianou Chapter 7, Theorem 7.7, probability-space completion

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem realLevyTripletAndLeftVersionPreservedByCompletionV1
    {Omega : Type} [m : MeasurableSpace Omega] (P : Measure Omega)
    (X Xleft : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft) :
    let X' (t : NNReal) (w : NullMeasurableSpace Omega P) := X t w
    let Xleft' (t : NNReal) (w : NullMeasurableSpace Omega P) := Xleft t w
    IsRealLevyProcess P.completion X' ∧ IsLevyKhintchineTriplet P.completion X' b sigma2 Pi ∧
      Kyprianou.Ch05.IsLeftLimitVersion P.completion X' Xleft' := by sorry
