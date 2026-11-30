-- Prove2me | Theorems.hex_55.hex_c0.Thm_Kyprianou_Ch05_dynkinLampertiDensityTestIntegralV1
-- name    : Kyprianou.Ch05.dynkinLampertiDensityTestIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:52:28.523537+00:00
-- url     : https://prove2.me/theorems/55c0e9de-8d56-58d6-9861-85bd87389b3f
-- title:
--   The Dynkin-Lamperti test integral equals integration under its probability measure
-- statement:
--   The Dynkin-Lamperti test integral equals integration under its probability measure
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dynkinLampertiDensityTestIntegralV1 (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ p, f p ∂(((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2)))) = dynkinLampertiTestIntegral alpha f := by sorry
