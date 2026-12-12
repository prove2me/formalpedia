-- Prove2me | Theorems.hex_51.hex_19.Thm_KSumFreeDilatesSharp_two_set_dilate_bootstrap_step_alg
-- name    : KSumFreeDilatesSharp.two_set_dilate_bootstrap_step_alg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:15:26.86663+00:00
-- url     : https://prove2.me/theorems/5119cab9-3ebb-5799-aeb9-d0d050e3b2c9
-- title:
--   Two set dilate bootstrap step alg: Exact integer-scaled algebraic steps of the two-set dilate-subset bootstrap:
-- statement:
--   Exact integer-scaled algebraic steps of the two-set dilate-subset bootstrap:
--       For all integers `k >= 2`, `2*(k+1) <= u < k*(k+1)`, and nonnegative sizes
--       `|X|, |Y|, |X_j|, |Y_j|` with `|X| >= 1`, `|X_j| <= |X|`, `|Y_j| <= |Y|`,
--       verifies all five inductive closure cases for
--         `(k+1) * |k*X - Y| >= u * |X| + (k+1) * |Y| - (k+1) * C_u`
--       stepping `u -> u + 1` with `C_{u+1} >= max(2 * C_u, k * (k - 1))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.two_set_dilate_bootstrap_step_alg` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L16-L153

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.two_set_dilate_bootstrap_step_alg
    (k u nX nY nXj nYj Cu Cu1 : Int)
    (hk : 2 ≤ k)
    (hu_lo : 2 * (k + 1) ≤ u)
    (hu_hi : u + 1 ≤ k * (k + 1))
    (hX : 1 ≤ nX)
    (_hCu_nn : 1 ≤ Cu)
    (hCu1_2 : 2 * Cu ≤ Cu1)
    (hCu1_kk : k * (k - 1) ≤ Cu1) :
    -- Case 1 (FD mod k): k*|X| + |Y| - k >= ((u+1)/(k+1))*|X| + |Y| - C_{u+1}
    ((k + 1) * (k * nX + nY - k) ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 2 (X_j = empty): (|X| + |Y_j| - 1) + (u/(k+1))*|X| + (|Y| - |Y_j|) - C_u
    ((k + 1) * (nX + nYj - 1) + (u * nX + (k + 1) * (nY - nYj) - (k + 1) * Cu)
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 3 (small class (k+1)*|X_j| <= |X|):
    ((k + 1) * nXj ≤ nX →
      (k + 1) * (nX + nYj - 1) + (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
        ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 4a (non-FD Y'_j with (k+1)*|X_w| >= |X|):
    ((u * nXj + (k + 1) * nYj - (k + 1) * Cu) + nX +
      (u * (nX - nXj) + (k + 1) * (nY - nYj) - (k + 1) * Cu)
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) ∧
    -- Case 4b (all m <= k-1 classes Y'_j are FD mod k):
    ((k + 1) * (k * nX + nY - k * (k - 1))
      ≥ (u + 1) * nX + (k + 1) * nY - (k + 1) * Cu1) := by sorry
