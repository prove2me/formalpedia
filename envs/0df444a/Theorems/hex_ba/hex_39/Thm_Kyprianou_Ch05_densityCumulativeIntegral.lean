-- Prove2me | Theorems.hex_ba.hex_39.Thm_Kyprianou_Ch05_densityCumulativeIntegral
-- name    : Kyprianou.Ch05.densityCumulativeIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:45:41.826489+00:00
-- url     : https://prove2.me/theorems/ba39854c-dfbc-4bcb-9fcc-41fc43d94338
-- title:
--   The cumulative mass of a nonnegative measurable density is its integral over the positive interval.
-- statement:
--   The cumulative mass of a nonnegative measurable density is its integral over the positive interval.
-- source:
--   Kyprianou (2006), Chapter 5, monotone density theorem

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.densityCumulativeIntegral (U : Measure Real) (u : Real → Real)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hn : ∀ x : Real, 0 ≤ x → 0 ≤ u x) (hm : Measurable u) (x : Real) :
    (cumulativePotential U x).toReal = ∫ t in Ioc 0 x, u t := by sorry
