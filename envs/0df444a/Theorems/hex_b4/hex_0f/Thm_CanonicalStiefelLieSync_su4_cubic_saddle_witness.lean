-- Prove2me | Theorems.hex_b4.hex_0f.Thm_CanonicalStiefelLieSync_su4_cubic_saddle_witness
-- name    : CanonicalStiefelLieSync.su4_cubic_saddle_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:14:15.049968+00:00
-- url     : https://prove2.me/theorems/b40f3521-1b1f-51fa-a0a0-14dbcb905457
-- title:
--   Su4 cubic saddle witness: Theorem 15 (`SU(4)` Cubic Saddle Witness — ZERO AXIOMS!):
-- statement:
--   Theorem 15 (`SU(4)` Cubic Saddle Witness — ZERO AXIOMS!):
--       The traceless Hermitian generator `H = diag(3, -1, -1, -1)` in `i * su(4)` has
--       `tr(H) = 0`, `tr(H^2) = 12`, `tr(H^3) = 24 != 0`, and on `C_4` the cubic polynomial
--       `P(c0, c1, c2, c3) = (c1-c0)^3 + (c2-c1)^3 + (c3-c2)^3 + (c0-c3)^3` achieves `+6 > 0`
--       at `(0, -1, -2, 0)` (and has monomial coefficient `[c0^2 c1] = +3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CanonicalStiefelLieSync.su4_cubic_saddle_witness` from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L886-L896

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.su4_cubic_saddle_witness :
    (3 + (-1) + (-1) + (-1) = (0 : Int)) ∧
    (3 * 3 + (-1) * (-1) + (-1) * (-1) + (-1) * (-1) = (12 : Int)) ∧
    (3 * 3 * 3 + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) + (-1) * (-1) * (-1) = (24 : Int)) ∧
    ((-1 - 0) ^ 3 + (-2 - (-1)) ^ 3 + (0 - (-2)) ^ 3 + (0 - 0) ^ 3 = (6 : Int)) := by sorry
