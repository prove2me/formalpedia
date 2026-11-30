-- Prove2me | Theorems.hex_4d.hex_d3.Thm_Kyprianou_Ch06_Bridges_shiftedStoppedCadlagV2
-- name    : Kyprianou.Ch06.Bridges.shiftedStoppedCadlagV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:24:13.175015+00:00
-- url     : https://prove2.me/theorems/4dd3c557-8bc5-54b1-b1b3-3ce2f3761e57
-- title:
--   Shifted stopped càdlàg excursion paths
-- statement:
--   A shifted càdlàg function, frozen at an arbitrary value at a finite stopping horizon, is right continuous and admits left limits; an infinite horizon is allowed.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Group
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Shifting a càdlàg path and then freezing it at a possibly new endpoint
value preserves right continuity and all positive-time left limits. -/
theorem Kyprianou.Ch06.Bridges.shiftedStoppedCadlagV2 (f : NNReal → Real) (a : NNReal) (c z : Real)
    (life : WithTop NNReal)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t, 0 < t → ∃ y : Real,
      Tendsto f (nhdsWithin t (Iio t)) (𝓝 y)) :
    let g : NNReal → Real := fun r =>
      if life ≠ ⊤ ∧ life.untopD 0 ≤ r then z else f (a+r)-c
    (∀ r, ContinuousWithinAt g (Ici r) r) ∧
    (∀ r, 0 < r → ∃ y : Real, Tendsto g (nhdsWithin r (Iio r)) (𝓝 y)) := by
  sorry
