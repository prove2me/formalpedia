-- Prove2me | Theorems.hex_70.hex_0b.Thm_Kyprianou_Ch05_levyTailDensityMeasurableFiniteLaplace
-- name    : Kyprianou.Ch05.levyTailDensityMeasurableFiniteLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:53:18.185025+00:00
-- url     : https://prove2.me/theorems/700b6ff5-3783-5786-948f-169c6891b3ce
-- title:
--   Lévy-tail density is measurable with finite positive transforms
-- statement:
--   Lévy-tail density is measurable with finite positive transforms
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.13 and Lemma 5.17.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.levyTailDensityMeasurableFiniteLaplace
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi) :
    Measurable (fun x : Real => (Pi (Ioi x)).toReal) ∧
    ∀ s : Real, 0 < s →
      positiveLaplace
        (((volume : Measure Real).restrict (Ici 0)).withDensity
          (fun x : Real => ENNReal.ofReal ((Pi (Ioi x)).toReal)))
        s ≠ ⊤ := by sorry
