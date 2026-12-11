-- Prove2me | Theorems.hex_a8.hex_e4.Thm_HunterOddResolution_n3_higher_degree_root_brackets_k3_k4
-- name    : HunterOddResolution.n3_higher_degree_root_brackets_k3_k4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:49:22.26792+00:00
-- url     : https://prove2.me/theorems/a8e4c4b6-b7ac-57ad-adfb-8abece632f9e
-- title:
--   N3 higher degree root brackets k3 k4: 14. Exact n = 3 higher-degree critical-point polynomial root brackets for 2k = 6, 8
-- statement:
--   14. Exact n = 3 higher-degree critical-point polynomial root brackets for 2k = 6, 8.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HunterOddResolution.n3_higher_degree_root_brackets_k3_k4` from `lean/HunterOddResolution.lean` (`ARR-2026-378GWFZM8589MAZB`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Continuous-Measure Variational Framework for Hunter's Conjecture, Exact Odd-Dimension Spherical Minima (n=3 and Degree 4), and the Universal 20k(k-1)/(9n^3) Par", AIRR.SCIENCE record ARR-2026-378GWFZM8589MAZB, https://airr.science/papers/ARR-2026-378GWFZM8589MAZB/ — lean/HunterOddResolution.lean#L216-L225

theorem HunterOddResolution.n3_higher_degree_root_brackets_k3_k4 :
    let Q6 (p q : Int) : Int :=
      p^5 + 2 * p^4 * q - 6 * p^3 * q^2 + 8 * p^2 * q^3 - 5 * p * q^4 - 6 * q^5
    let Q8 (p q : Int) : Int :=
      p^7 + 4 * p^6 * q - 12 * p^5 * q^2 + 20 * p^4 * q^3 - 25 * p^3 * q^4
      + 24 * p^2 * q^5 - 14 * p * q^6 - 8 * q^7
    Q6 142972 100000 < 0 ∧ Q6 142973 100000 > 0 ∧
    Q8 134444 100000 < 0 ∧ Q8 134445 100000 > 0 := by sorry
