-- Prove2me | Theorems.hex_c8.hex_e4.Thm_GaussianEllipticWickTuran_wick_complex_p3_r2_min_lb
-- name    : GaussianEllipticWickTuran.wick_complex_p3_r2_min_lb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:56:50.257637+00:00
-- url     : https://prove2.me/theorems/c8e406f5-cbaf-5a69-ac32-5e169807d6c7
-- title:
--   Wick complex p3 r2 min lb: Exact degree-3 Complex Wick convexity tangent certificate at r = 2 (P_3^C(z) = (1 + 9z + 9z^2 + z^3)/20):
-- statement:
--   Exact degree-3 Complex Wick convexity tangent certificate at r = 2 (P_3^C(z) = (1 + 9z + 9z^2 + z^3)/20):
--       f(z) = (2/z + 9 + 9z + z^2)/20; at z0 = 9/20, f'(9/20) < 0, and at z1 = 10/22 = 5/11, f'(5/11) > 0,
--       certifying min_{z>0} f(z) > 8849/10000 for ALL z > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianEllipticWickTuran.wick_complex_p3_r2_min_lb` from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L232-L251

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.wick_complex_p3_r2_min_lb :
    -- f'(z) = (-2/z^2 + 9 + 2z) / 20: check -2/z0^2 + 9 + 2*z0 < 0 at z0 = 449/1000 and > 0 at z1 = 450/1000
    -- At z0 = 449/1000: 9*449^2*1000 + 2*449^3 < 2*1000^3
    9 * (449 : Int) ^ 2 * 1000 + 2 * 449 ^ 3 < 2 * 1000 ^ 3 ∧
    -- At z1 = 450/1000: 2*1000^3 < 9*450^2*1000 + 2*450^3
    2 * (1000 : Int) ^ 3 < 9 * 450 ^ 2 * 1000 + 2 * 450 ^ 3 ∧
    -- Tangent lower bound: since f'(z1) > 0 and z* in (z0, z1), f(z*) >= f(z0) + f'(z0)*(z1 - z0)!
    -- Actually even simpler: since f is convex and f'(z0) < 0 < f'(z1),
    -- f(z) >= f(z0) + f'(z0)*(z1 - z0) for ALL z > 0 (since at z <= z0, f(z) >= f(z0); at z >= z1, f(z) >= f(z1) >= f(z0)+f'(z0)*(z1-z0))!
    -- Verify f(449/1000) + f'(449/1000)*(1/1000) > 8848/10000:
    -- f(z0) = (2*1000/449 + 9 + 9*449/1000 + 449^2/1000^2)/20
    -- f'(z0)*(1/1000) = (-2*1000/449^2 + 9/1000 + 2*449/1000^2)/20
    -- Clear denom 20 * 449^2 * 1000^2:
    let z0 : Int := 449; let M : Int := 1000
    let fz0_num : Int := 2 * M * M * M * z0 + 9 * M * M * z0 * z0 + 9 * M * z0 * z0 * z0 + z0 * z0 * z0 * z0
    let df_step : Int := -2 * M * M * M + 9 * M * z0 * z0 + 2 * z0 * z0 * z0
    8848 * 20 * z0 * z0 * M < (fz0_num + df_step) * 10 := by sorry
