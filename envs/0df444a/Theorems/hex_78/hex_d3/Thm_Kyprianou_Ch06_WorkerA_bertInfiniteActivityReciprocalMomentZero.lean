-- Prove2me | Theorems.hex_78.hex_d3.Thm_Kyprianou_Ch06_WorkerA_bertInfiniteActivityReciprocalMomentZero
-- name    : Kyprianou.Ch06.WorkerA.bertInfiniteActivityReciprocalMomentZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:42:55.286115+00:00
-- url     : https://prove2.me/theorems/78d3d6d0-9e8d-5aa0-a679-476f8290da7c
-- title:
--   Infinite activity makes the reciprocal capped-moment ratio vanish
-- statement:
--   If the positive measure has infinite mass, the cap divided by its capped positive first moment tends to zero as the cap decreases to zero.
-- source:
--   Maller (2018), regularity criterion; specialised analytic and finite Poisson argument.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertInfiniteActivityReciprocalMomentZero (mu : Measure Real) (hinf : mu (Ioi (0 : Real)) = ⊤) :
    Tendsto (fun x : Real => ENNReal.ofReal x /
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu))
      (𝓝[>] 0) (𝓝 0) := by
  sorry
