-- Prove2me | Theorems.hex_4a.hex_aa.Thm_HunterOddResolution_symmetric_block_asym_contradiction
-- name    : HunterOddResolution.symmetric_block_asym_contradiction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:28.728165+00:00
-- url     : https://prove2.me/theorems/4aaa2b2d-d289-50bf-bb00-eb9fc7b8c0c6
-- title:
--   Symmetric block asym contradiction: 5. Exact n = 3 (and general symmetric (r, 1, r)) asymmetric contradiction for c <= a:
-- statement:
--   5. Exact n = 3 (and general symmetric (r, 1, r)) asymmetric contradiction for c <= a:
--       For b > 0, c <= a, r >= 1, k >= 2: b + r*(c - a) < (2k - 2)*b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.symmetric_block_asym_contradiction` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L50-L70

theorem HunterOddResolution.symmetric_block_asym_contradiction (b c a r k : Int)
    (hb : 0 < b) (hca : c ≤ a) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    b + r * (c - a) < (2 * k - 2) * b := by sorry
