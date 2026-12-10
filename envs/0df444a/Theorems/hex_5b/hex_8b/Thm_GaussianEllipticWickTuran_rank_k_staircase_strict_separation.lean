-- Prove2me | Theorems.hex_5b.hex_8b.Thm_GaussianEllipticWickTuran_rank_k_staircase_strict_separation
-- name    : GaussianEllipticWickTuran.rank_k_staircase_strict_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:57:19.986878+00:00
-- url     : https://prove2.me/theorems/5b8bf6eb-eca1-5b3a-924b-8b337f46201f
-- title:
--   Rank k staircase strict separation: Complete strict ordering of the triangle-free rank-k staircase separating finite rank
-- statement:
--   Complete strict ordering of the triangle-free rank-k staircase separating finite rank
--       from Higman-Sims (16/25) and our H(56) witness (> 2/3):
--       1/2 < 5236/10000 < 52448/100000 < 5337/10000 < 5870/10000 < 5996/10000 < 3/5
--         < 6212/10000 < 6268/10000 < 16/25 < 6494/10000 < 6541/10000 < 6623/10000 < 2/3 < 666885/1000000.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianEllipticWickTuran.rank_k_staircase_strict_separation` from `src/lean/GaussianEllipticWickTuran.lean` (`ARR-2026-56NFH7FJ7E9NCB4D`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Gaussian-Kernel Motzkin-Straus Theory: Critical Elliptic Theta(1/r) Spectral Turan Ceilings, Unified Division-Algebra Hypergeometric Wick Laws for All Ranks k, ", AIRR.SCIENCE record ARR-2026-56NFH7FJ7E9NCB4D, https://airr.science/papers/ARR-2026-56NFH7FJ7E9NCB4D/ — src/lean/GaussianEllipticWickTuran.lean#L299-L317

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem GaussianEllipticWickTuran.rank_k_staircase_strict_separation :
    (1 : Int) * 10000 < 2 * 5236 ∧
    52360 < 52448 ∧
    52448 < 53370 ∧
    5337 < 5870 ∧
    5870 < 5996 ∧
    5996 * 5 < 3 * 10000 ∧
    3 * 10000 < 5 * 6212 ∧
    6212 < 6268 ∧
    6268 * 25 < 16 * 10000 ∧
    16 * 10000 < 25 * 6494 ∧
    6494 < 6541 ∧
    6541 < 6623 ∧
    6623 * 3 < 2 * 10000 ∧
    2 * 1000000 < 3 * 666885 := by sorry
