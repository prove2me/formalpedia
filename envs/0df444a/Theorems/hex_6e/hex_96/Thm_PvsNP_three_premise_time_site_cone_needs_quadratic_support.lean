-- Prove2me | Theorems.hex_6e.hex_96.Thm_PvsNP_three_premise_time_site_cone_needs_quadratic_support
-- name    : PvsNP.three_premise_time_site_cone_needs_quadratic_support
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:21:57.819927+00:00
-- url     : https://prove2.me/theorems/6e961b55-0997-53db-8e91-91d935873656
-- title:
--   Three-premise ground derivation support has quadratic size
-- statement:
--   Let a finite support of time-site pairs contain a terminal conclusion. Every positive-clock conclusion requires its three adjacent sites at the previous clock. Then the support contains at least (T+1)² pairs, including when subproofs are shared.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.three_premise_time_site_cone_needs_quadratic_support (used : Finset (ℕ × ℤ))
    (closed : ∀ t z, (t + 1, z) ∈ used →
      (t, z - 1) ∈ used ∧ (t, z) ∈ used ∧ (t, z + 1) ∈ used)
    (time : ℕ) (origin : ℤ) (terminal : (time, origin) ∈ used) :
    (time + 1)^2 ≤ used.card := by sorry
