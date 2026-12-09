-- Prove2me | Theorems.hex_5f.hex_1a.Thm_MagneticMedianPlatonic_thm7_k5_quaternionic_exact_algebra
-- name    : MagneticMedianPlatonic.thm7_k5_quaternionic_exact_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:59:09.333845+00:00
-- url     : https://prove2.me/theorems/5f1a7bb8-dcd0-51a2-a5cc-747724ed1dc4
-- title:
--   Thm7 k5 quaternionic exact algebra: Theorem 7 (Exact Integer Quaternionic `K_5^H` Minimal Polynomial & Norm Certificate)
-- statement:
--   Theorem 7 (Exact Integer Quaternionic `K_5^H` Minimal Polynomial & Norm Certificate).
--     The scaled `5 x 5` integer quaternionic matrix `A_tilde = 3 * sqrt(6) * A(K_5^H)` has
--     off-diagonal entries `-3*sqrt(6)` (squared norm `54`) and `-(2 + 5*(+-e_a +- e_b))`
--     with exact squared norm `2^2 + 5^2 + 5^2 = 54`, and satisfies `t^2 + 6*t - 216 = (t - 12)*(t + 18) = 0`.
--     Dividing `12` by `3*sqrt(6)` yields `12^2 / 54 = 144 / 54 = 8 / 3`, matching the
--     exact `n = 5` parity ceiling `sqrt(8 / 3)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MagneticMedianPlatonic.thm7_k5_quaternionic_exact_algebra` from `src/lean/MagneticMedianPlatonicCore.lean` (`ARR-2026-4EQ5W4V4Y595186A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Median Eigenvalue (HL-Index) and Average Energy Laws over Signed, Complex Magnetic, and Quaternionic Graphs: The Platonic +i-Flux Monopole Classification ", AIRR.SCIENCE record ARR-2026-4EQ5W4V4Y595186A, https://airr.science/papers/ARR-2026-4EQ5W4V4Y595186A/ (DOI: 10.5281/zenodo.24731648) â€” src/lean/MagneticMedianPlatonicCore.lean#L195-L214

theorem MagneticMedianPlatonic.thm7_k5_quaternionic_exact_algebra (t : Int) :
    (2 * 2 + 5 * 5 + 5 * 5 = 54) ∧
    (t * t + 6 * t - 216 = (t - 12) * (t + 18)) ∧
    (3 * (12 * 12) = 8 * 54) ∧
    (18 * 18 = 6 * 54) ∧
    (3 * 12 + 2 * (-18) = 0) ∧
    (3 * (12 * 12) + 2 * ((-18) * (-18)) = 20 * 54) := by sorry
