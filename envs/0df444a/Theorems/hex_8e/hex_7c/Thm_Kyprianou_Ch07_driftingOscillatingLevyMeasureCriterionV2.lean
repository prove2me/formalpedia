-- Prove2me | Theorems.hex_8e.hex_7c.Thm_Kyprianou_Ch07_driftingOscillatingLevyMeasureCriterionV2
-- name    : Kyprianou.Ch07.driftingOscillatingLevyMeasureCriterionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:46:06.900189+00:00
-- url     : https://prove2.me/theorems/8e7c53cf-d154-4d11-ab9a-bb6b276ac7e9
-- title:
--   Theorem 7.2: corrected extended-mean and Lévy jump-tail drift trichotomy
-- statement:
--   A real Lévy process drifts down for a strictly negative extended mean or a finite positive-jump ratio test with undefined mean; it drifts up for the reflected conditions. A nontrivial process oscillates for finite zero mean or when both undefined-mean tests diverge. The integrated tails start at one and the outer jump magnitudes exceed two.
-- source:
--   Sato, Basic results on Lévy processes (2001), Theorem 5.8, https://ksato.jp/pdf/th5-8.pdf; Kyprianou (2006), Theorem 7.2.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- Theorem 7.2(i)-(iii): full trichotomy determined by the
extended mean of X_1 or, when undefined, the large-jump ratio tests with lower cutoff one and outer cutoff two.
The zero-mean oscillation clause excludes the identically-zero law,
an unstated exception in the printed source. -/
theorem driftingOscillatingLevyMeasureCriterionV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi) :
    (((positiveMeanPart P X < negativeMeanPart P X) ∨
       (HasUndefinedLevyMean P X ∧ negativeDriftTailTestV2 Pi < ⊤) →
       DriftsToNegInfinity P X) ∧
     ((negativeMeanPart P X < positiveMeanPart P X) ∨
       (HasUndefinedLevyMean P X ∧ positiveDriftTailTestV2 Pi < ⊤) →
       DriftsToPosInfinity P X) ∧
     (((positiveMeanPart P X = negativeMeanPart P X ∧
        positiveMeanPart P X < ⊤) ∨
       (HasUndefinedLevyMean P X ∧
        negativeDriftTailTestV2 Pi = ⊤ ∧
        positiveDriftTailTestV2 Pi = ⊤)) →
       IsNontrivialLevyProcess P X →
       OscillatesAtInfinity P X)) := by
  sorry

end Kyprianou.Ch07
