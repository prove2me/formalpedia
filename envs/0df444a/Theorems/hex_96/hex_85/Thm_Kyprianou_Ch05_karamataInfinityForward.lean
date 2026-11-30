-- Prove2me | Theorems.hex_96.hex_85.Thm_Kyprianou_Ch05_karamataInfinityForward
-- name    : Kyprianou.Ch05.karamataInfinityForward
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:16.503063+00:00
-- url     : https://prove2.me/theorems/96850565-baf7-5116-9981-c98d17257169
-- title:
--   Karamata Tauberian implication at infinity
-- statement:
--   Karamata Tauberian implication at infinity
-- source:
--   Kyprianou (2006), Theorems 5.13 and 5.14, Corollary 5.15.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.karamataInfinityForward
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0) :
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal / (theta ^ (-rho) * L (1 / theta))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) atTop (nhds 1) := by sorry
