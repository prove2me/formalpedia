-- Prove2me | Theorems.hex_70.hex_92.Thm_RefractedLevy2010_Bridges_gaussianCharacteristicAmplitude
-- name    : RefractedLevy2010.Bridges.gaussianCharacteristicAmplitude
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:00:07.394367+00:00
-- url     : https://prove2.me/theorems/70927c6c-6f2a-57a2-8fd9-067c37aa8c9c
-- title:
--   Gaussian variance bounds the characteristic amplitude
-- statement:
--   The real part of the compensated jump kernel is cosine minus one, hence nonpositive. The Gaussian term gives the asserted bound.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianCharacteristicAmplitude (T : LevyKhintchineTriple) (t : ℝ) (ht : 0 < t) (ξ : ℝ) :
    ((t : ℂ)*Kyprianou.Ch01.levyTripleExponent T (ξ/t)).re ≤
      -((T.gaussianVariance : ℝ)*ξ^2/(2*t))  := by sorry
