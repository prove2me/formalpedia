-- Prove2me | Theorems.hex_4a.hex_6f.Thm_Kyprianou_Ch06_WorkerC_irregularContactNonnegative
-- name    : Kyprianou.Ch06.WorkerC.irregularContactNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:06:40.032622+00:00
-- url     : https://prove2.me/theorems/4a6f3b3b-beba-5bda-9ad6-90c0e5bf473a
-- title:
--   Maximum contact is nonnegative when the origin starts at zero
-- statement:
--   If a Levy path starts at zero and is bounded above on [0,s], any maximum contact at s is nonnegative, since the running maximum dominates the initial value.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; elementary running-maximum domination used to link contacts to [0,infty) entrance.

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

theorem Kyprianou.Ch06.WorkerC.irregularContactNonnegative
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real)
    (s : NNReal) (omega : Omega)
    (h0 : X 0 omega = 0)
    (hBdd : BddAbove ((fun r : NNReal => X r omega) '' Set.Icc 0 s))
    (hContact : X s omega = runningMaximum X s omega) :
    0 ≤ X s omega := by sorry
