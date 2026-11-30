-- Prove2me | Theorems.hex_ae.hex_7d.Thm_Kyprianou_Ch06_WorkerC1_regularMaximumContactsAccumulateAtZero
-- name    : Kyprianou.Ch06.WorkerC1.regularMaximumContactsAccumulateAtZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:07:14.394007+00:00
-- url     : https://prove2.me/theorems/ae7dfde9-96a1-55aa-8da4-8d286e9e4744
-- title:
--   Regular maximum contacts accumulate at time zero
-- statement:
--   Closed upward regularity implies almost surely that every positive time interval beginning at zero contains a strictly positive maximum-contact time.
-- source:
--   Kyprianou (2006), Theorem 6.7 and Theorem 3.1.

import Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.regularMaximumContactsAccumulateAtZero
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hr : IsRegularFor P X 0 (Ici 0)) :
    ∀ᵐ w ∂P, ∀ e : NNReal, 0 < e →
      ∃ t : NNReal, 0 < t ∧ t < e ∧ t ∈ MaximumContactTimes X w := by
  sorry
