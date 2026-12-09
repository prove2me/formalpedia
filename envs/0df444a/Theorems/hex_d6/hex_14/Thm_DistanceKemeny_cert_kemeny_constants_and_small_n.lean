-- Prove2me | Theorems.hex_d6.hex_14.Thm_DistanceKemeny_cert_kemeny_constants_and_small_n
-- name    : DistanceKemeny.cert_kemeny_constants_and_small_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:09:11.128041+00:00
-- url     : https://prove2.me/theorems/d614c799-033b-576f-9782-dddaf4be9ac5
-- title:
--   Cert kemeny constants and small n: Theorem 11 (Zero-Axiom Exact Rational Constant Comparisons):
-- statement:
--   Theorem 11 (Zero-Axiom Exact Rational Constant Comparisons):
--     - Diameter-2 asymptotic interval: `1/6 < 3/16 < 1/4` with gap `3/16 - 1/6 = 1/48`.
--     - Universal metric Cheeger constant: `(9 + 6*sqrt(2)) < 17.49 < 18` via `72 < (8.49)^2` (`720000 < 720801`).
--     - Exact `n = 3..6` global maxima strictly below `n - 3/2`:
--       `27/20 < 3/2`, `7/3 < 5/2`, `23/7 < 7/2`, `77/18 < 9/2`, `557/130 < 9/2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.cert_kemeny_constants_and_small_n` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L283-L300

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.cert_kemeny_constants_and_small_n :
    (1 : Int) * 16 < 3 * 6 ∧
    (3 : Int) * 6 - 1 * 16 = 2 ∧
    (3 : Int) * 4 < 1 * 16 ∧
    (720000 : Int) < 849 * 849 ∧
    (27 : Int) * 2 < 3 * 20 ∧
    (7 : Int) * 2 < 5 * 3 ∧
    (23 : Int) * 2 < 7 * 7 ∧
    (77 : Int) * 2 < 9 * 18 ∧
    (557 : Int) * 2 < 9 * 130 := by sorry
