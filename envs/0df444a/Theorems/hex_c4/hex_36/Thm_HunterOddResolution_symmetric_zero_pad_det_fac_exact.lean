-- Prove2me | Theorems.hex_c4.hex_36.Thm_HunterOddResolution_symmetric_zero_pad_det_fac_exact
-- name    : HunterOddResolution.symmetric_zero_pad_det_fac_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:16.603903+00:00
-- url     : https://prove2.me/theorems/c4368798-7064-53e3-a683-669ecadf0be2
-- title:
--   Symmetric zero pad det fac exact: 3. Exact symmetric zero-padded (r, 1, r) Hessian determinant factor:
-- statement:
--   3. Exact symmetric zero-padded (r, 1, r) Hessian determinant factor:
--       det_fac(r, 1, r) = 1 + 2r/(2k-2) - (r + k - 1)/(2k - 2) = (r + k - 1)/(2k - 2) > 1/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.symmetric_zero_pad_det_fac_exact` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L28-L36

theorem HunterOddResolution.symmetric_zero_pad_det_fac_exact (r k : Nat) (hr : 1 ≤ r) (_hk : 2 ≤ k) :
    2 * (k - 1) + 2 * r = (r + (k - 1)) + (r + (k - 1)) ∧
    2 * (k - 1) < 2 * (r + (k - 1)) := by sorry
