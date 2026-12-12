-- Prove2me | Theorems.hex_74.hex_8b.Thm_ConjectureCSharpExt_covering_union_bound_min_6_factors
-- name    : ConjectureCSharpExt.covering_union_bound_min_6_factors
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:26:51.590378+00:00
-- url     : https://prove2.me/theorems/748b3dd6-0a1a-593c-92bf-96e7e86dffd9
-- title:
--   Covering union bound min 6 factors: Exact integer union bound for a normal covering `A = ⋃_{j=1}^k K_j` with `1_A ∈ ⋂ K_j`:
-- statement:
--   Exact integer union bound for a normal covering `A = ⋃_{j=1}^k K_j` with `1_A ∈ ⋂ K_j`:
--   If `|A| >= 2`, `|A| <= 1 + ∑_{j=1}^k (|K_j| - 1)`, and every quotient satisfies `|A : K_j| >= 5`
--   (i.e. `5 * |K_j| <= |A|`), then `k >= 6`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ConjectureCSharpExt.covering_union_bound_min_6_factors` from `lean/ConjectureCSharpExt.lean` (`ARR-2026-13ZRYKP1RX94DRKF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Counterexamples to Conjecture C: 2,166,998x Minimal-Order Reduction via 2^{1+4}_-, All-Finite-Group Quotient Minimality (|A| >= 25, k >= 6), Fitting-Heigh", AIRR.SCIENCE record ARR-2026-13ZRYKP1RX94DRKF, https://airr.science/papers/ARR-2026-13ZRYKP1RX94DRKF/ (DOI: 10.5281/zenodo.24731854) — lean/ConjectureCSharpExt.lean#L31-L53

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem ConjectureCSharpExt.covering_union_bound_min_6_factors
    (a k sumK : Nat)
    (ha : 2 ≤ a)
    (hk_pos : 1 ≤ k)
    (hcover : a + k ≤ 1 + sumK)
    (hidx5 : 5 * sumK ≤ k * a) :
    6 ≤ k := by sorry
