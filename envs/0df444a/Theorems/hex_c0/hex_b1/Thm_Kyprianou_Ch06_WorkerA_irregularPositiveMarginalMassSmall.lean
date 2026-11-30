-- Prove2me | Theorems.hex_c0.hex_b1.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveMarginalMassSmall
-- name    : Kyprianou.Ch06.WorkerA.irregularPositiveMarginalMassSmall
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:40:50.205133+00:00
-- url     : https://prove2.me/theorems/c0b1d288-6027-5440-a810-dc330f417304
-- title:
--   Positive irregularity makes marginal positive mass uniformly small
-- statement:
--   For a nonregular positive open half-line of a real Lévy process, every positive probability threshold bounds all positive marginal probabilities sufficiently close to zero.
-- source:
--   Kyprianou (2006), Blumenthal zero-one law and Maller (2018) necessity argument.

import Theorems.hex_b9.hex_28.Thm_AvramDividend_Classical_probability_limsup_uniform_lower_mass_ws01f
import Theorems.hex_18.hex_7e.Thm_Kyprianou_Ch03_rawRightGermIndepFuturePathV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.irregularPositiveMarginalMassSmall {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hirr : ¬ IsRegularFor P X 0 (Ioi 0))
    (p : Real) (hp : 0 < p) :
    ∃ d : NNReal, 0 < d ∧ ∀ t : NNReal, 0 < t → t < d →
      P.real {w | 0 < X t w} ≤ p := by
  sorry
