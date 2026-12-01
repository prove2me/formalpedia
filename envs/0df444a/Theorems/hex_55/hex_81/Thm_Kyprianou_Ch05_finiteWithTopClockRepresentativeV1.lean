-- Prove2me | Theorems.hex_55.hex_81.Thm_Kyprianou_Ch05_finiteWithTopClockRepresentativeV1
-- name    : Kyprianou.Ch05.finiteWithTopClockRepresentativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:46:51.231016+00:00
-- url     : https://prove2.me/theorems/55819d1c-4225-5930-a5f8-76c86061f2a5
-- title:
--   finiteWithTopClockRepresentativeV1
-- statement:
--   Extract a globally measurable finite-time representative, with arbitrary value zero at infinity.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.finiteWithTopClockRepresentativeV1
    {Omega : Type} [MeasurableSpace Omega]
    (tau : Omega → WithTop NNReal) (hTau : Measurable tau) :
    ∃ r : Omega → NNReal, Measurable r ∧
      ∀ w, tau w ≠ ⊤ → tau w = (r w : WithTop NNReal) := by sorry
