-- Prove2me | Theorems.hex_94.hex_39.Thm_family118_bin_packing_patterns_and_cover_threshold
-- name    : family118_bin_packing_patterns_and_cover_threshold
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T14:46:01.658681+00:00
-- url     : https://prove2.me/theorems/943962a8-5276-5a9a-bc41-3d7415e48962
-- title:
--   The four bin-packing score patterns and exact normalized cover threshold
-- statement:
--   For five items in the thirteen subclasses of the Family 118 bin-packing reduction, the ten primary score digits give zero exactly for the four manuscript patterns, for any integer radix at least 21. At rho = 1/8 and x = d/K > 6 the final normalized cover-size inequality holds for every 0 ≤ u = k/n ≤ 1 exactly for x ≥ 219 + √45657. The paper’s advertised sufficient parameter max(72K,120K/rho) is 960K at rho = 1/8. These statements cover the local score encoding and one scalar inequality.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/d3c9ed4b63fc341ef3751850996937506c7bf443/rows/118/ledger/lean

import Mathlib
open scoped BigOperators

theorem family118_bin_packing_patterns_and_cover_threshold :
    (∀ (c : Fin 13 → ℕ), (∑ i, c i) = 5 → ∀ b : ℤ, 21 ≤ b →
      let digits : List ℤ :=
        [5 * ((c 0 : ℤ) + c 1 + c 2) - 5,
         5 * ((c 3 : ℤ) + c 4) - 5,
         5 * ((c 5 : ℤ) + c 6 + c 7) - 5,
         5 * ((c 8 : ℤ) + c 9) - 5,
         5 * ((c 10 : ℤ) + c 11 + c 12) - 5,
         (c 0 : ℤ) + c 1 - c 10,
         (c 3 : ℤ) - c 10 - c 11,
         (c 5 : ℤ) + c 6 - c 10 - c 11,
         (c 8 : ℤ) - c 10 - c 11,
         (c 1 : ℤ) - c 6]
      digits.foldr (fun d v => d + b * v) 0 = 0 ↔
        c = ![1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0] ∨
        c = ![0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0] ∨
        c = ![0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0] ∨
        c = ![0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1]) ∧
    (∀ x : ℝ, 6 < x →
      ((∀ u : ℝ, 0 ≤ u → u ≤ 1 → 6 * u / (x - 6) + 48 / x ≤ 1 / 8) ↔
        219 + Real.sqrt 45657 ≤ x)) ∧
    (∀ K : ℝ, 0 ≤ K → max (72 * K) (120 * K / (1 / 8)) = 960 * K) := by sorry
