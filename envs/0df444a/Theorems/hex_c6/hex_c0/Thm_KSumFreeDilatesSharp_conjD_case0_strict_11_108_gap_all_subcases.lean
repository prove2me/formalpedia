-- Prove2me | Theorems.hex_c6.hex_c0.Thm_KSumFreeDilatesSharp_conjD_case0_strict_11_108_gap_all_subcases
-- name    : KSumFreeDilatesSharp.conjD_case0_strict_11_108_gap_all_subcases
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:17:33.851209+00:00
-- url     : https://prove2.me/theorems/c6c05872-8cd2-5250-9663-04b5a178d09f
-- title:
--   Conj D case0 strict 11 108 gap all subcases: NEW Theorem 3a: Elementary unconditional strict gap `mu(P) <= 11/108` (`< 1/9 = 12/108`)
-- statement:
--   NEW Theorem 3a: Elementary unconditional strict gap `mu(P) <= 11/108` (`< 1/9 = 12/108`)
--       for EVERY measurable 3-sum-free subset `P subset [a, b]` in Case 0 (`mu(N) = 0`,
--       `a >= 1/9`, `3*b <= 2/3 + a`), across all three endpoint regimes:
--         (0a) `2*b <= 3*a`: `mu(P) <= b - a <= 2/21 < 11/108`;
--         (0b) `3*a <= 2*b` and `b <= 2*a`: `3*x1 + z <= 2*b - 3*a` with `x1 >= muP - b/3`,
--              `z >= muP - (2*a - b)` => `4*muP <= 2*b - a` => `108*muP <= 11*D`;
--         (0c) `2*a <= b`: `3*x1 + muP + x3 <= 2*b - 3*a` with `muP = x1 + x2 + x3`,
--              `x2 <= 2*a - (2/3)*b`, `x3 <= b - 2*a` => `4*muP <= 2*b - a` => `108*muP <= 11*D`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.conjD_case0_strict_11_108_gap_all_subcases` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L907-L934

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.conjD_case0_strict_11_108_gap_all_subcases
    (D a b muP x1 x2 x3 z : Int)
    (_hD : 0 < D) (ha : D ≤ 9 * a) (hb : 9 * b ≤ 2 * D + 3 * a) :
    -- Subcase 0a: 2*b <= 3*a => 21*muP <= 2*D (and 108*muP <= 11*D)
    ((2 * b ≤ 3 * a → muP ≤ b - a → 21 * muP ≤ 2 * D ∧ 108 * muP ≤ 11 * D)) ∧
    -- Subcase 0b: 3*a <= 2*b <= 4*a => 4*muP <= 2*b - a => 108*muP <= 11*D
    ((3 * x1 + z ≤ 2 * b - 3 * a →
      3 * muP - b ≤ 3 * x1 →
      muP - (2 * a - b) ≤ z →
      4 * muP ≤ 2 * b - a ∧ 108 * muP ≤ 11 * D)) ∧
    -- Subcase 0c: 2*a <= b => 4*muP <= 2*b - a => 108*muP <= 11*D
    ((muP = x1 + x2 + x3 →
      3 * x1 + muP + x3 ≤ 2 * b - 3 * a →
      3 * x2 ≤ 6 * a - 2 * b →
      x3 ≤ b - 2 * a →
      4 * muP ≤ 2 * b - a ∧ 108 * muP ≤ 11 * D)) := by sorry
