-- Prove2me | Theorems.hex_73.hex_64.Thm_rogozinRawPathStrictPassageTerminalBoundEventV1
-- name    : rogozinRawPathStrictPassageTerminalBoundEventV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:39:30.344653+00:00
-- url     : https://prove2.me/theorems/73647e34-9284-5e77-bff2-1b3374c6121b
-- title:
--   A measurable strict-passage terminal event on raw paths
-- statement:
--   Use only rational-time coordinates. The countable infimum of eligible positive rational hits equals the physical strict-entry time on right-continuous paths, and a second rational approximation tests the stopped value.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_e2.hex_23.Thm_Kyprianou_Ch03_expClockRationalBetweenV1
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinRawPathStrictPassageTerminalBoundEventV1 (a b : ℝ) :
    ∃ S : Set (ℝ × (NNReal → ℝ)), MeasurableSet S ∧
      ∀ (x : ℝ) (f : NNReal → ℝ),
        (∀ t : NNReal, ContinuousWithinAt f (Ici t) t) →
        ((x,f) ∈ S ↔
          let T := Kyprianou.Ch06.firstEntranceTime (fun t (_ : Unit) => f t) x (Ioi a) ()
          T ≠ ⊤ ∧ x + f (T.untopD 0) ≤ b) := by sorry
