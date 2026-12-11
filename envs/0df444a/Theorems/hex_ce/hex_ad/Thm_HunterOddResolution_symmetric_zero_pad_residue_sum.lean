-- Prove2me | Theorems.hex_ce.hex_ad.Thm_HunterOddResolution_symmetric_zero_pad_residue_sum
-- name    : HunterOddResolution.symmetric_zero_pad_residue_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:48:22.729203+00:00
-- url     : https://prove2.me/theorems/ceadadcb-9a3e-53ef-a348-ee04769de749
-- title:
--   Symmetric zero pad residue sum: 4. Exact symmetric zero-padded (r, 1, r) residue sum:
-- statement:
--   4. Exact symmetric zero-padded (r, 1, r) residue sum:
--       (r + 1) - (r + k - 1) = -(k - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.symmetric_zero_pad_residue_sum` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L38-L48

theorem HunterOddResolution.symmetric_zero_pad_residue_sum (r k : Int) :
    (r + 1) - (r + k - 1) = -(k - 2) := by sorry
