-- Prove2me | Theorems.hex_95.hex_c8.Thm_NullConeGravity_clock_admission_upper_of_weyl_loop
-- name    : NullConeGravity.clock_admission_upper_of_weyl_loop
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T00:53:25.363146+00:00
-- url     : https://prove2.me/theorems/95c8a4a0-0114-5efe-acea-5c5d64b00d80
-- title:
--   Upper bound on clock admission from a bounded Weyl-loop readout
-- statement:
--   A unitary loop and a density-dressed seed give an upper bound on an admitted component. The bound uses a known pairing with the admitted row, its norm and motion estimates, and the real part of one loop expectation on the seed.
-- source:
--   https://arxiv.org/html/2611.34924v1#S4.E27

import Mathlib

open scoped InnerProductSpace

theorem NullConeGravity.clock_admission_upper_of_weyl_loop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (W : H ≃ₗᵢ[ℂ] H) (seed row : H) (admitted motion : ℝ)
    (nonnegAdmitted : 0 ≤ admitted) (nonnegMotion : 0 ≤ motion)
    (pairing : ‖inner ℂ seed row‖ = admitted ^ 2)
    (rowBound : ‖row‖ ≤ Real.sqrt (4 / 3) * admitted)
    (motionBound : ‖row - W row‖ ≤ motion * admitted) :
    admitted ≤
      (Real.sqrt (4 / 3) *
        Real.sqrt (2 * ‖seed‖ ^ 2 + 2 * (inner ℂ seed (W seed)).re) +
        ‖seed‖ * motion) / 2 := by
  sorry
