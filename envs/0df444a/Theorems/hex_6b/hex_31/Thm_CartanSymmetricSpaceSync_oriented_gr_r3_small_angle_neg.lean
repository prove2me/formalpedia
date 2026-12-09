-- Prove2me | Theorems.hex_6b.hex_31.Thm_CartanSymmetricSpaceSync_oriented_gr_r3_small_angle_neg
-- name    : CartanSymmetricSpaceSync.oriented_gr_r3_small_angle_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:35:01.928804+00:00
-- url     : https://prove2.me/theorems/6b31c07b-12c0-5167-b0a5-3b8a3f0c8239
-- title:
--   Oriented gr r3 small angle neg
-- statement:
--   Theorem 4.9: Exact sign-change witness for oriented real Grassmannian Gr~_R(r, d) in Plucker embedding (Open Problem 2).
--       For 3 <= r <= d - 3, the small-angle linear coefficient -2*(r - 2)*(d - r - 2) is strictly negative;
--       explicitly for Gr~_R(3, 6) at cos(alpha) = 24/25: T = 2*(1 - 24/25)*(4 - 5*24/25) = -40/625 = -8/125 < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanSymmetricSpaceSync.oriented_gr_r3_small_angle_neg` from `lean/CartanSymmetricSpaceSync.lean` (`ARR-2026-3X1X7GYZDN96TTSF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Cartan Symmetric Space Synchronization Dichotomy: Universal Hermitian Benignness, Master beta-Grassmannian Identities, and Simply-Connected Central Obstruct", AIRR.SCIENCE record ARR-2026-3X1X7GYZDN96TTSF, https://airr.science/papers/ARR-2026-3X1X7GYZDN96TTSF/ â€” lean/CartanSymmetricSpaceSync.lean#L404-L413

theorem CartanSymmetricSpaceSync.oriented_gr_r3_small_angle_neg (r d : Int) (hr : 3 ≤ r) (hdr : 3 ≤ d - r) :
    -((r - 2) * (d - r - 2)) < 0 ∧
    2 * (25 - 24 : Int) * (4 * 25 - 5 * 24) = -40 ∧ (-40 : Int) < 0 := by sorry
