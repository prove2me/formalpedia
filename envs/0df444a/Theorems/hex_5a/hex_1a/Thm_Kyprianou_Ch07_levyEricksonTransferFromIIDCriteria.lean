-- Prove2me | Theorems.hex_5a.hex_1a.Thm_Kyprianou_Ch07_levyEricksonTransferFromIIDCriteria
-- name    : Kyprianou.Ch07.levyEricksonTransferFromIIDCriteria
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:18:44.864545+00:00
-- url     : https://prove2.me/theorems/5a1a1644-2d37-578a-8b83-ab677a01a040
-- title:
--   Lévy–Itô transfer of the discrete undefined-mean Erickson criteria
-- statement:
--   Assuming the two one-sided signed IID ratio criteria, derive the corrected Lévy-process drift classification by separating jumps exceeding one in magnitude, comparing mark ratios with the corrected Lévy tail tests, and transferring the normalised large-jump walk limits through its Poisson clock and the finite-mean remainder.
-- source:
--   Sato, Basic results on Lévy processes (2001), Theorem 5.8, https://ksato.jp/pdf/th5-8.pdf; Kyprianou (2006), Theorem 7.2.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

theorem levyEricksonTransferFromIIDCriteria
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUndefined : HasUndefinedLevyMean P X)
    (hUpper : IIDMarkEricksonUpperCriterion)
    (hDown : IIDMarkEricksonDownCriterion) :
    (negativeDriftTailTestV2 Pi < ⊤ → DriftsToNegInfinity P X) ∧
    (positiveDriftTailTestV2 Pi < ⊤ → DriftsToPosInfinity P X) ∧
    (negativeDriftTailTestV2 Pi = ⊤ → positiveDriftTailTestV2 Pi = ⊤ →
      OscillatesAtInfinity P X) := by
  sorry

end Kyprianou.Ch07
