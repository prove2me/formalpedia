-- Prove2me | Theorems.hex_95.hex_a1.Thm_Kyprianou_Ch06_WorkerA_bertCappedMomentMonotoneRatios
-- name    : Kyprianou.Ch06.WorkerA.bertCappedMomentMonotoneRatios
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:42:51.864625+00:00
-- url     : https://prove2.me/theorems/95a1a6f0-b9e8-571a-9499-25a903db8347
-- title:
--   Capped Lévy moment and reciprocal normalised ratio are increasing
-- statement:
--   For any measure, the capped positive first moment and the ratio of the cap to that moment are nondecreasing for positive caps.
-- source:
--   Maller (2018), regularity criterion; specialised analytic and finite Poisson argument.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertCappedMomentMonotoneRatios (mu : Measure Real) :
    MonotoneOn (fun x : Real => ∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) ∂mu) (Ioi 0) ∧
    MonotoneOn (fun x : Real => ENNReal.ofReal x /
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu)) (Ioi 0) := by
  sorry
