-- Prove2me | Theorems.hex_53.hex_9b.Thm_Kyprianou_Ch07_Bridges_finiteZeroMeanLevyOscillates
-- name    : Kyprianou.Ch07.Bridges.finiteZeroMeanLevyOscillates
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:36:31.391908+00:00
-- url     : https://prove2.me/theorems/539bbdc7-1784-5296-98bd-47cfa0762d79
-- title:
--   Nontrivial finite zero-mean Lévy process oscillates
-- statement:
--   Finite equal mean parts give an integrable time-one increment of mean zero. The integer mesh has stationary shifted path laws and integrable zero-mean increments; the stationary future supremum theorem excludes negative drift. Reflecting excludes positive drift. Theorem 7.1 then forces both sign integrals to diverge, giving oscillation for the nontrivial Lévy law.
-- source:
--   Kyprianou (2006), Theorem 7.2(iii), defined zero-mean branch.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.finiteZeroMeanLevyOscillates {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hEqual : Kyprianou.Ch07.positiveMeanPart P X = Kyprianou.Ch07.negativeMeanPart P X)
    (hFin : Kyprianou.Ch07.positiveMeanPart P X < ⊤)
    (hNontrivial : Kyprianou.Ch07.IsNontrivialLevyProcess P X) :
    Kyprianou.Ch07.OscillatesAtInfinity P X := by
  sorry
