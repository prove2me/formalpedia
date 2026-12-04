-- Prove2me | Theorems.hex_94.hex_10.Thm_Kyprianou_Ch07_occupationTimeFiniteOfEventuallyOutsideV2
-- name    : Kyprianou.Ch07.occupationTimeFiniteOfEventuallyOutsideV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:26:01.709436+00:00
-- url     : https://prove2.me/theorems/94105097-ece8-5520-b230-ed3a7200e80d
-- title:
--   Eventual avoidance gives finite Lévy occupation
-- statement:
--   A real path that remains outside (-a,a) after one finite time has finite total occupation of (-a,a), bounded by the measure of a single bounded interval. This deterministic fact needs no path regularity.
-- source:
--   Kyprianou (2006), first edition, Theorem 7.5, printed p. 184; deterministic path component.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.occupationTimeFiniteOfEventuallyOutsideV2
    {Ω : Type} (X : NNReal → Ω → Real) (a : Real) (w : Ω)
    (H : ∃ T : NNReal, ∀ t ≥ T, a ≤ |X t w|) :
    occupationTime X a w < ⊤ := by
  sorry
