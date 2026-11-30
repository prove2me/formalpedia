-- Prove2me | Theorems.hex_7b.hex_f1.Thm_Kyprianou_Ch05_dynkinLampertiReflectedLawV1
-- name    : Kyprianou.Ch05.dynkinLampertiReflectedLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:52:35.568382+00:00
-- url     : https://prove2.me/theorems/7bf1557a-b18f-5244-9517-a4ef2c6e047c
-- title:
--   Reflected and swapped Dynkin-Lamperti law is a non-Dirac probability
-- statement:
--   Reflected and swapped Dynkin-Lamperti law is a non-Dirac probability
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dynkinLampertiReflectedLawV1 (alpha : Real) (ha : 0 < alpha) (hb : alpha < 1) :
    let D := ((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))
    let M := D.map (fun p : Real × Real => (1-p.2,p.1))
    IsProbabilityMeasure M ∧ ¬∃ z : Real × Real, M = Measure.dirac z := by sorry
