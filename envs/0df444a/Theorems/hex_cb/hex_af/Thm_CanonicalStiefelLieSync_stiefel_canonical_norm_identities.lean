-- Prove2me | Theorems.hex_cb.hex_af.Thm_CanonicalStiefelLieSync_stiefel_canonical_norm_identities
-- name    : CanonicalStiefelLieSync.stiefel_canonical_norm_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:14:02.681171+00:00
-- url     : https://prove2.me/theorems/cbaf68ab-b68c-5604-928d-e5afe755ff9a
-- title:
--   Stiefel canonical norm identities: Theorem 9 (Exact Tangent Norm Trace Identities across All Families):
-- statement:
--   Theorem 9 (Exact Tangent Norm Trace Identities across All Families):
--       Verifies the closed-form squared-norm sums `sum_A ||Z_X(A)||_F^2`:
--       - `St_R(r, d)` (`lam = 2`): `r*(d - r) + 2*r*(r - 1) = r*(d + r - 2)`
--       - `St_C(r, d)` (`lam = 1`): `2*r*(d - r) + r^2 = r*(2d - r) = dim_R St_C(r, d)`
--       - `St_H(r, d)` (`lam = 2`): `4*r*(d - r) + 8*r*(r - 1) + 12*r = 4*r*(d + r + 1)`
--       - `Sp(d)` (`r = d`, `lam = 2`): `4*d*(2d + 1) = 4 * dim_R Sp(d)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CanonicalStiefelLieSync.stiefel_canonical_norm_identities` from `lean/CanonicalStiefelLieSync.lean` (`ARR-2026-6RV8JCRV0X9GNAQ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean#L496-L524

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem CanonicalStiefelLieSync.stiefel_canonical_norm_identities (d r : Int) :
    (r * (d - r) + 2 * r * (r - 1) = r * (d + r - 2)) ∧
    (2 * r * (d - r) + r * r = r * (2 * d - r)) ∧
    (4 * r * (d - r) + 8 * r * (r - 1) + 12 * r = 4 * r * (d + r + 1)) := by sorry
