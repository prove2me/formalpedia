-- Prove2me | Theorems.hex_b0.hex_c8.Thm_HardyCarlemanHilbertOpial_hilbert_odd_sum_equals_n_sq
-- name    : HardyCarlemanHilbertOpial.hilbert_odd_sum_equals_n_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:38:00.519371+00:00
-- url     : https://prove2.me/theorems/b0c819a6-ea8a-5eb9-afe0-d1ae6e63a488
-- title:
--   Hilbert odd sum equals n sq: **Theorem 20** (`hilbert_odd_sum_equals_n_sq`):
-- statement:
--   **Theorem 20** (`hilbert_odd_sum_equals_n_sq`):
--       Genuine Nat induction for ALL `N : Nat` proving the asymptotic partial-fraction residue sum
--       `∑_{m=1}^N (2m - 1) = N^2`, which gives `lim_{x→∞} x*(1 - ∏_{m=1}^N (x-m)/(x+m-1)) = N^2`
--       and hence `1^T (H^(N))^{-1} 1 = N^2` for every `N ≥ 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.hilbert_odd_sum_equals_n_sq` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L872-L882

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.hilbert_odd_sum_equals_n_sq :
    ∀ N : Nat, sum1 (fun m => 2 * (m : Int) - 1) N = (N : Int) ^ 2 := by sorry
