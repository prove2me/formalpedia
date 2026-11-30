-- Prove2me | Theorems.hex_c6.hex_b4.Thm_Kyprianou_Ch06_Bridges_wienerHopfBoundaryProductV1
-- name    : Kyprianou.Ch06.Bridges.wienerHopfBoundaryProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:09:37.871544+00:00
-- url     : https://prove2.me/theorems/c6b43917-20a6-599c-80b8-c2767d423cd6
-- title:
--   Wiener–Hopf product at the zero-rate boundary
-- statement:
--   A factor product identity at all positive rates extends to the zero-rate boundary when both factors are right-continuous there.
-- source:
--   Kyprianou (2006), Theorem 6.16(iv)

import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
open Filter
open scoped Topology
set_option autoImplicit false

/-- The normalised interior factor product extends to the zero-rate boundary. -/
theorem Kyprianou.Ch06.Bridges.wienerHopfBoundaryProductV1 (f g : Real → Complex) (c psi : Complex)
    (hf : ContinuousWithinAt f (Set.Ioi 0) 0)
    (hg : ContinuousWithinAt g (Set.Ioi 0) 0)
    (h : ∀ r : Real, 0 < r → f r * g r = c * ((r : Complex) + psi)) :
    f 0 * g 0 = c * psi := by
  sorry
