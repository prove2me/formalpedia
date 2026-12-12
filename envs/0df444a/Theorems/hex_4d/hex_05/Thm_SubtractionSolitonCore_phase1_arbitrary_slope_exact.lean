-- Prove2me | Theorems.hex_4d.hex_05.Thm_SubtractionSolitonCore_phase1_arbitrary_slope_exact
-- name    : SubtractionSolitonCore.phase1_arbitrary_slope_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:51:59.944424+00:00
-- url     : https://prove2.me/theorems/4d056bab-5a77-51d1-bbd6-a0b11fd48e44
-- title:
--   Phase1 arbitrary slope exact: Theorem 11 (Exact Arbitrary-Slope Linear Scaling for Fixed `k`, `r = k`, `q → ∞`):
-- statement:
--   Theorem 11 (Exact Arbitrary-Slope Linear Scaling for Fixed `k`, `r = k`, `q → ∞`):
--       For `m = q(2k + 1) + k` and `c = m(2k - 1) - 1`, `q_P` exceeds `(k - 1) * c`
--       by an exact `O(k³)` offset independent of `q`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubtractionSolitonCore.phase1_arbitrary_slope_exact` from `src/lean/SubtractionSolitonCore.lean` (`ARR-2026-3BW0CKW16W9KNB78`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean#L516-L535

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem SubtractionSolitonCore.phase1_arbitrary_slope_exact (k q : Int) :
    let c := (q * (2 * k + 1) + k) * (2 * k - 1) - 1
    phase1PreperiodP k q k - (k - 1) * c = (k - 2) * (2 * k - 1) + 3 * k - 5 := by sorry
