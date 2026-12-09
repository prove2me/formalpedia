-- Prove2me | Theorems.hex_a0.hex_92.Thm_Noba2021_Bridges_finitePositiveJumpCoreExponentWithChapterEight
-- name    : Noba2021.Bridges.finitePositiveJumpCoreExponentWithChapterEight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:10:13.831244+00:00
-- url     : https://prove2.me/theorems/a092aa48-b179-5b34-b11f-24282e98effd
-- title:
--   Chapter 8 compatible FinitePositiveJumpCoreExponent
-- statement:
--   Use exactly the standard Chapter 8 exponent definition for the same Lévy process construction.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_2d.hex_ad.Thm_Noba2021_Bridges_positiveJumpExponentSplit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveJumpCoreExponentWithChapterEight (T : LevyKhintchineTriple)
    (hfin : T.levyMeasure (Ioi 0) < ⊤) :
    ∃ S : LevyKhintchineTriple,
      S.gaussianVariance=T.gaussianVariance ∧ S.levyMeasure=T.levyMeasure.restrict (Iio (0:ℝ)) ∧
      S.drift=T.drift-(∫ z in Ioi (0:ℝ), (if |z|<1 then z else 0) ∂T.levyMeasure) ∧
      ∀ ξ : ℝ, Kyprianou.Ch01.levyTripleExponent T ξ =
        Kyprianou.Ch01.levyTripleExponent S ξ+
          (∫ z in Ioi (0:ℝ), Complex.exp (Complex.I*((ξ*z:ℝ):ℂ))-1 ∂T.levyMeasure) := by sorry
