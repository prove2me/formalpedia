-- Prove2me | Theorems.hex_b7.hex_d8.Thm_HunterOddResolution_n7_transcritical_bifurcation_exact
-- name    : HunterOddResolution.n7_transcritical_bifurcation_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:58.696647+00:00
-- url     : https://prove2.me/theorems/b7d88a79-6201-5967-828e-6cc73aaf42b3
-- title:
--   N7 transcritical bifurcation exact: 10. Exact degree-4 transcritical bifurcation at n = 7, split (6, 1), t = 4:
-- statement:
--   10. Exact degree-4 transcritical bifurcation at n = 7, split (6, 1), t = 4:
--       h_4 = 110 / 22^2 = 5/22, critical point equations Q(1) = lam*1 and Q(-4) = lam*(-4),
--       and EXACT zero Hessian eigenvalue delta_u = Q'(u) - lam = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.n7_transcritical_bifurcation_exact` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L165-L180

theorem HunterOddResolution.n7_transcritical_bifurcation_exact :
    let h0 : Int := 1
    let h1 : Int := 6 - 4
    let h2 : Int := 21 - 6 * 4 + 16
    let h3 : Int := 56 - 21 * 4 + 6 * 16 - 64
    let h4 : Int := 126 - 56 * 4 + 21 * 16 - 6 * 64 + 256
    let norm2 : Int := 6 + 16
    h4 = 110 ∧ norm2 = 22 ∧
    h4 * 22 = 5 * norm2^2 ∧
    norm2 * (h3 + h2 + h1 + h0) = 4 * h4 ∧
    norm2 * (h3 - 4 * h2 + 16 * h1 - 64 * h0) = 4 * h4 * (-4) ∧
    norm2 * (h2 + 2 * h1 + 3 * h0) = 4 * h4 := by sorry
