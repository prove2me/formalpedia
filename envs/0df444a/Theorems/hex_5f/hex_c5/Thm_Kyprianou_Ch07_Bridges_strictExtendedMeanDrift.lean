-- Prove2me | Theorems.hex_5f.hex_c5.Thm_Kyprianou_Ch07_Bridges_strictExtendedMeanDrift
-- name    : Kyprianou.Ch07.Bridges.strictExtendedMeanDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:28:01.56204+00:00
-- url     : https://prove2.me/theorems/5fc5cbd0-7268-562b-8a92-ede6d32a011b
-- title:
--   Strict extended mean determines the Lévy drift direction
-- statement:
--   If the positive mean part exceeds the negative part, the negative part is finite. In the infinite-positive case, Exercise 7.2 gives divergence of the time-normalised process. Otherwise both parts are finite, the mean is strictly positive and the finite-mean strong law gives a positive linear lower bound. Reflect the process to obtain the strictly negative extended-mean result.
-- source:
--   Kyprianou (2006), Theorem 7.2(i)-(ii), defined nonzero mean branches.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.strictExtendedMeanDrift {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    (Kyprianou.Ch07.negativeMeanPart P X < Kyprianou.Ch07.positiveMeanPart P X →
      Kyprianou.Ch07.DriftsToPosInfinity P X) ∧
    (Kyprianou.Ch07.positiveMeanPart P X < Kyprianou.Ch07.negativeMeanPart P X →
      Kyprianou.Ch07.DriftsToNegInfinity P X) := by
  sorry
