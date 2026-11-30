-- Prove2me | Theorems.hex_72.hex_40.Thm_Kyprianou_Ch05_positiveLaplaceAntitoneSupported
-- name    : Kyprianou.Ch05.positiveLaplaceAntitoneSupported
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:23:22.279333+00:00
-- url     : https://prove2.me/theorems/72404f49-94bc-509a-8736-ba7445200420
-- title:
--   Laplace transform is antitone for a measure supported on the nonnegative half-line
-- statement:
--   Laplace transform is antitone for a measure supported on the nonnegative half-line
-- source:
--   Kyprianou (2006), Theorem 5.13.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveLaplaceAntitoneSupported
    (U : Measure Real) (hs : U (Iio 0) = 0) :
    Antitone (positiveLaplace U) := by sorry
