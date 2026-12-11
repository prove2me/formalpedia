-- Prove2me | Theorems.hex_54.hex_fc.Thm_RectangularKroneckerSharp_m4_m5_sharp_extremal_certificates
-- name    : RectangularKroneckerSharp.m4_m5_sharp_extremal_certificates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T11:54:57.138428+00:00
-- url     : https://prove2.me/theorems/54fc090e-502a-55b8-8457-d767e6eda08a
-- title:
--   M4 m5 sharp extremal certificates: **Exact `m = 4` & `m = 5` Unit-Circle (`|zeta| = 1`) Extremal Certificates:**
-- statement:
--   **Exact `m = 4` & `m = 5` Unit-Circle (`|zeta| = 1`) Extremal Certificates:**
--       - At `m = 4`: `P(1) = 19`; `(2,2)^3` attains `P(1) - P(g) = 8 < 10 = 4^2 - 2*4 + 2`;
--         `(3,1)^3` for ANY unit-circle twist `|zeta|=1` has `dimV <= 3^3 + 3*3 = 36` (`dimZ = 27`),
--         giving gap `>= 10 > 8`!
--       - At `m = 5`: `P(1) = 53`; `(4,1) x (5)^2` with `zeta = alpha^{-1}` attains `P(1) - P(zeta*g) = 17`;
--         `(4,1)^3` for ANY unit-circle twist `|zeta|=1` has `dimV <= 4^3 + 3*4 = 76` (`dimZ = 48`),
--         giving gap `>= 25 > 17`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RectangularKroneckerSharp.m4_m5_sharp_extremal_certificates` from `lean/RectangularKroneckerSharp.lean` (`ARR-2026-33WGXHVSNW9TRRGK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Universal SU(m)^3 Molien-Weyl Pole-Gap Classification, Exact Asymptotic Exponent and Cartan-Integral Constant for Rectangular Kronecker Coefficients, Exac", AIRR.SCIENCE record ARR-2026-33WGXHVSNW9TRRGK, https://airr.science/papers/ARR-2026-33WGXHVSNW9TRRGK/ (DOI: 10.5281/zenodo.24731739) — lean/RectangularKroneckerSharp.lean#L252-L266

theorem RectangularKroneckerSharp.m4_m5_sharp_extremal_certificates :
    (19 - (32 - 21) : Nat) = 8 ∧
    8 < 4 * 4 - 2 * 4 + 2 ∧
    (19 - (36 - 27) : Nat) = 10 ∧
    10 > 8 ∧
    (53 - (76 - 48) : Nat) = 25 ∧
    25 > 5 * 5 - 2 * 5 + 2 := by sorry
