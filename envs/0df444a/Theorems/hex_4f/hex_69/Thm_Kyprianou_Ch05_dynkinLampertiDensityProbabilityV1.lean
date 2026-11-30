-- Prove2me | Theorems.hex_4f.hex_69.Thm_Kyprianou_Ch05_dynkinLampertiDensityProbabilityV1
-- name    : Kyprianou.Ch05.dynkinLampertiDensityProbabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:52:43.364558+00:00
-- url     : https://prove2.me/theorems/4f69b297-5c90-57e4-9a08-0e5c2666b76f
-- title:
--   The Dynkin-Lamperti density defines a probability measure
-- statement:
--   The Dynkin-Lamperti density defines a probability measure
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dynkinLampertiDensityProbabilityV1 (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    IsProbabilityMeasure (((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))) := by sorry
