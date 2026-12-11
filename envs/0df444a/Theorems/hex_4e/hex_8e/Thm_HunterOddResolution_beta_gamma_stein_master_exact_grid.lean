-- Prove2me | Theorems.hex_4e.hex_8e.Thm_HunterOddResolution_beta_gamma_stein_master_exact_grid
-- name    : HunterOddResolution.beta_gamma_stein_master_exact_grid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:34.540618+00:00
-- url     : https://prove2.me/theorems/4e8e7b72-a410-5a41-bd29-4382315bd8e1
-- title:
--   Beta gamma stein master exact grid: 16. Exact Beta-Gamma Stein Master Identity verified on concrete integer parameter grid
-- statement:
--   16. Exact Beta-Gamma Stein Master Identity verified on concrete integer parameter grid.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.beta_gamma_stein_master_exact_grid` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L237-L249

theorem HunterOddResolution.beta_gamma_stein_master_exact_grid :
    let check_k2 (a b t : Int) : Prop :=
      let A := a + 1
      let B := b + 1
      let ht3_x6 := A * (A + 1) * (A + 2) - 3 * A * (A + 1) * B * t
                    + 3 * A * B * (B + 1) * t^2 - B * (B + 1) * (B + 2) * t^3
      let ht2_x2 := A * (A + 1) - 2 * A * B * t + B * (B + 1) * t^2
      let ht1_x1 := A - B * t
      ht3_x6 + 3 * (t - 1) * ht2_x2 = (a - b * t) * ht2_x2 + 2 * (a + b + 3) * t * ht1_x1
    check_k2 2 1 2 ∧ check_k2 3 2 3 ∧ check_k2 5 1 4 ∧
    check_k2 7 3 5 ∧ check_k2 10 9 2 ∧ check_k2 1 1 7 := by sorry
