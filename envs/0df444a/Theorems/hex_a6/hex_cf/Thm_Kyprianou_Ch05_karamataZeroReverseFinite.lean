-- Prove2me | Theorems.hex_a6.hex_cf.Thm_Kyprianou_Ch05_karamataZeroReverseFinite
-- name    : Kyprianou.Ch05.karamataZeroReverseFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:15:31.37901+00:00
-- url     : https://prove2.me/theorems/a6cf8665-96ad-4802-9eaf-59824a0c25ec
-- title:
--   Karamata Abelian implication at zero with finite transforms
-- statement:
--   Karamata Abelian implication at zero with finite transforms
-- source:
--   Kyprianou (2006), Theorems 5.13 and 5.14, Corollary 5.15.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.karamataZeroReverseFinite
    (U : Measure Real) (L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 ≤ rho)
    (hSupport : U (Iio 0) = 0)
    (hFinite : ∀ t : Real, 0 < t → positiveLaplace U t ≠ ⊤) :
    Tendsto (fun x : Real => (cumulativePotential U x).toReal / (x ^ rho * L x / Real.Gamma (1 + rho))) (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) →
    Tendsto (fun theta : Real => (positiveLaplace U theta).toReal / (theta ^ (-rho) * L (1 / theta))) atTop (nhds 1) := by sorry
