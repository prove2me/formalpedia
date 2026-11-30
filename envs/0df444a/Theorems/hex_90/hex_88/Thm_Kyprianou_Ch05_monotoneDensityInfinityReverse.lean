-- Prove2me | Theorems.hex_90.hex_88.Thm_Kyprianou_Ch05_monotoneDensityInfinityReverse
-- name    : Kyprianou.Ch05.monotoneDensityInfinityReverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:31.370865+00:00
-- url     : https://prove2.me/theorems/90887ed0-8ea9-51b5-ba2d-7420c566d5b4
-- title:
--   Integrated density asymptotic at infinity
-- statement:
--   Integrated density asymptotic at infinity
-- source:
--   Kyprianou (2006), Theorems 5.13 and 5.14, Corollary 5.15.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.monotoneDensityInfinityReverse
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L) (hRho : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    Tendsto (fun x : Real => u x / (x ^ (rho - 1) * L x / Real.Gamma rho)) atTop (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) atTop (nhds 1) := by sorry
