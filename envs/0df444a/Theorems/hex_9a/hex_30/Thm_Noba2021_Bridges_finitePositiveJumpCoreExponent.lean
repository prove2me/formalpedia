-- Prove2me | Theorems.hex_9a.hex_30.Thm_Noba2021_Bridges_finitePositiveJumpCoreExponent
-- name    : Noba2021.Bridges.finitePositiveJumpCoreExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:22:48.990756+00:00
-- url     : https://prove2.me/theorems/9a308280-c9c0-5e59-9ebb-fb722042928c
-- title:
--   Construct the negative-core triplet with the compensation-corrected drift
-- statement:
--   Removing a finite positive jump region leaves the original Gaussian part and negative Lévy measure, with the exact drift shift required by the original truncation convention.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_d1.hex_ad.Def_Kyprianou_Ch01_LevyTripletExponentTargeted
import Theorems.hex_2d.hex_ad.Thm_Noba2021_Bridges_positiveJumpExponentSplit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveJumpCoreExponent (T : LevyKhintchineTriple)
    (hfin : T.levyMeasure (Ioi 0) < ⊤) :
    ∃ S : LevyKhintchineTriple,
      S.gaussianVariance=T.gaussianVariance ∧ S.levyMeasure=T.levyMeasure.restrict (Iio (0:ℝ)) ∧
      S.drift=T.drift-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂T.levyMeasure) ∧
      ∀ ξ : ℝ, Kyprianou.Ch01.levyTripleExponent T ξ =
        Kyprianou.Ch01.levyTripleExponent S ξ+
          (∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂T.levyMeasure) := by sorry
