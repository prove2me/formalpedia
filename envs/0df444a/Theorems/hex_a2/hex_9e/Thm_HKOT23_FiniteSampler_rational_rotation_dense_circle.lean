-- Prove2me | Theorems.hex_a2.hex_9e.Thm_HKOT23_FiniteSampler_rational_rotation_dense_circle
-- name    : HKOT23.FiniteSampler.rational_rotation_dense_circle
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T19:09:29.671635+00:00
-- url     : https://prove2.me/theorems/a29e7459-68b3-561c-b813-27d10520f86a
-- title:
--   Dense powers of the rational rotation with cosine three fifths
-- statement:
--   Let alpha be the angle in [0, pi] whose cosine is 3/5. Its sine is 4/5, and the integer multiples of alpha form a dense subset of the circle of circumference 2 pi.
-- source:
--   Classical Niven theorem and density of irrational circle rotations. Used in the rational local basis walk for https://arxiv.org/abs/2302.14066, Appendix C.

import Mathlib

set_option autoImplicit false
set_option linter.all false

theorem HKOT23.FiniteSampler.rational_rotation_dense_circle :
    let a := Real.arccos (3/5)
    Real.cos a = 3/5 ∧ Real.sin a = 4/5 ∧
      DenseRange (fun n : ℤ => n • (a : AddCircle (2*Real.pi))) := by sorry
