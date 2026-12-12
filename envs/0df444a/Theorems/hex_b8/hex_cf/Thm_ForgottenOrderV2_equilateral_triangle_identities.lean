-- Prove2me | Theorems.hex_b8.hex_cf.Thm_ForgottenOrderV2_equilateral_triangle_identities
-- name    : ForgottenOrderV2.equilateral_triangle_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:58.955366+00:00
-- url     : https://prove2.me/theorems/b8cf8e28-8850-59c8-b52b-55ecf23130e7
-- title:
--   Equilateral triangle identities: Equilateral three-kick triangular balance & area identity (Theorem 4.1):
-- statement:
--   Equilateral three-kick triangular balance & area identity (Theorem 4.1):
--   Working in the 2D real Hilbert plane spanned by orthonormal `(e1, e2)` (representing `A/sqrt(k)` and `B/sqrt(k)`),
--   with coordinates scaled by `2` to avoid fractions and `s3` denoting `sqrt(3)` (so `s3^2 = 3`):
--   `u1 = (2, 0)`, `u2 = (-1, -s3)`, `u3 = (-1, s3)`.
--   They sum to `(0, 0)`, each has squared norm `4`, and the 2D oriented wedge `u1_x * u2_y - u1_y * u2_x = -2 s3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.equilateral_triangle_identities` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L131-L158

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.equilateral_triangle_identities (s3 : Int) (hs3 : s3 * s3 = 3) :
    (2 + (-1) + (-1) = 0) ∧
    (0 + (-s3) + s3 = 0) ∧
    (2 * 2 + 0 * 0 = 4) ∧
    ((-1) * (-1) + (-s3) * (-s3) = 4) ∧
    ((-1) * (-1) + s3 * s3 = 4) ∧
    ((2 * (-s3) - 0 * (-1)) * (2 * (-s3) - 0 * (-1)) = 12) := by sorry
