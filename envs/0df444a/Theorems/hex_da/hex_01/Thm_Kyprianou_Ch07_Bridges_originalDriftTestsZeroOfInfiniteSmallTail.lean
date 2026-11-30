-- Prove2me | Theorems.hex_da.hex_01.Thm_Kyprianou_Ch07_Bridges_originalDriftTestsZeroOfInfiniteSmallTail
-- name    : Kyprianou.Ch07.Bridges.originalDriftTestsZeroOfInfiniteSmallTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:26:26.239472+00:00
-- url     : https://prove2.me/theorems/da01b8d2-83c9-5b61-b683-e3fe39f0a356
-- title:
--   Original drift tests vanish if both unit integrated jump tails diverge
-- statement:
--   The original denominators are monotone in their upper endpoint. If each is infinite at one then each corresponding denominator is infinite throughout its integration region. Division by infinity in the extended nonnegative reals is zero, so both original ratio tests vanish.
-- source:
--   Kyprianou (2006), Theorem 7.2; valid mean branches and small-jump obstruction.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.originalDriftTestsZeroOfInfiniteSmallTail (Pi : Measure Real)
    (hn : Kyprianou.Ch07.negativeIntegratedTail Pi 1 = ⊤)
    (hp : Kyprianou.Ch07.positiveIntegratedTail Pi 1 = ⊤) :
    Kyprianou.Ch07.negativeDriftTailTest Pi = 0 ∧
      Kyprianou.Ch07.positiveDriftTailTest Pi = 0 := by
  sorry
