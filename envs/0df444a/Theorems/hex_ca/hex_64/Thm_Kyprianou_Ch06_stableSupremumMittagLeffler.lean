-- Prove2me | Theorems.hex_ca.hex_64.Thm_Kyprianou_Ch06_stableSupremumMittagLeffler
-- name    : Kyprianou.Ch06.stableSupremumMittagLeffler
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:34:24.493223+00:00
-- url     : https://prove2.me/theorems/ca64fd84-549d-5804-8817-da5f57a2c98f
-- title:
--   Stable supremum Mittag-Leffler transform
-- statement:
--   Stable supremum Mittag-Leffler transform
-- source:
--   Kyprianou (2006), Exercise 6.6(i)–(ii), printed p. 176; two-up PDF p. 93. T=0 boundary correction documented in source issues.; exact component of Kyprianou.Ch06.spectrallyNegativeStablePositivityAndSupremumV2

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem stableSupremumMittagLeffler
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    (∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega,
        Real.exp (-theta * runningMaximum X t omega) ∂P) =
        ∑' n : Nat,
          ((-theta * ((t : Real) ^ (1 / alpha))) ^ n) /
            Real.Gamma (1 + (n : Real) / alpha)) := by
  sorry

end Kyprianou.Ch06
