-- Prove2me | Theorems.hex_5b.hex_63.Thm_YangMillsClassGapCore_product_gap_min_formula
-- name    : YangMillsClassGapCore.product_gap_min_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:27:58.300727+00:00
-- url     : https://prove2.me/theorems/5b632ca6-e70f-5b38-9545-09366ccbd82e
-- title:
--   Product gap min formula: Universal product-group gap formula (Proposition 5.4(i)): for any two
-- statement:
--   Universal product-group gap formula (Proposition 5.4(i)): for any two
--   nontrivial spectra `c1, c2` with `c1 0 = 0, c2 0 = 0` and minima `g1, g2`
--   attained at arbitrary nontrivial indices `n1 ≥ 1` and `m1 ≥ 1`, every
--   nontrivial product mode `(n, m) ≠ (0, 0)` satisfies `min g1 g2 ≤ c1 n + c2 m`,
--   and the bound is attained by `(n1, 0)` or `(0, m1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.product_gap_min_formula` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L414-L446

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.product_gap_min_formula
    (c1 c2 : Nat → Nat) (g1 g2 n1 m1 : Nat)
    (hc1_zero : c1 0 = 0) (hc2_zero : c2 0 = 0)
    (hc1_min : ∀ n, 1 ≤ n → g1 ≤ c1 n)
    (hc2_min : ∀ m, 1 ≤ m → g2 ≤ c2 m)
    (_hn1 : 1 ≤ n1) (_hm1 : 1 ≤ m1)
    (hc1_att : c1 n1 = g1) (hc2_att : c2 m1 = g2) :
    (∀ n m, (n ≠ 0 ∨ m ≠ 0) → Nat.min g1 g2 ≤ c1 n + c2 m)
    ∧ (c1 n1 + c2 0 = Nat.min g1 g2 ∨ c1 0 + c2 m1 = Nat.min g1 g2) := by sorry
