-- Prove2me | Theorems.hex_ad.hex_40.Thm_ShapiroKaramataAczelVascGeometry_all_N_doubly_stochastic_l2_contraction
-- name    : ShapiroKaramataAczelVascGeometry.all_N_doubly_stochastic_l2_contraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:12:49.946032+00:00
-- url     : https://prove2.me/theorems/ad40a815-89ef-5d04-bcc7-5d07a4a9a203
-- title:
--   All N doubly stochastic l2 contraction: **Theorem 12** (`all_N_doubly_stochastic_l2_contraction`):
-- statement:
--   **Theorem 12** (`all_N_doubly_stochastic_l2_contraction`):
--       Universal all-`N` doubly-stochastic `L^2` variance contraction identity:
--       for ANY `N : Nat` and ANY nonnegative integer matrix `P : Nat → Nat → Int` with constant
--       row and column sums `W` (`∑_j P i j = W` and `∑_i P i j = W`),
--       `W^2 * ∑_{j=1}^N x_j^2 - ∑_{i=1}^N (∑_{j=1}^N P i j * x_j)^2
--        = ∑_{i=1}^N ∑_{1 ≤ j < k ≤ N} P i j * P i k * (x_j - x_k)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShapiroKaramataAczelVascGeometry.all_N_doubly_stochastic_l2_contraction` from `src/lean/ShapiroKaramataAczelVascGeometry.lean` (`ARR-2026-0ECR78DGJ99QFTM1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean#L500-L570

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry

theorem ShapiroKaramataAczelVascGeometry.all_N_doubly_stochastic_l2_contraction (P : Nat → Nat → Int) (x : Nat → Int) (W : Int) (N : Nat)
    (hnnP : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → 0 ≤ P i j)
    (hrow : ∀ i, 1 ≤ i → i ≤ N → sum1 (fun j => P i j) N = W)
    (hcol : ∀ j, 1 ≤ j → j ≤ N → sum1 (fun i => P i j) N = W) :
    W ^ 2 * sum1 (fun j => x j ^ 2) N
        - sum1 (fun i => (sum1 (fun j => P i j * x j) N) ^ 2) N
      = sum1 (fun i => sumPairs (fun j k => P i j * P i k * (x j - x k) ^ 2) N) N ∧
    sum1 (fun i => (sum1 (fun j => P i j * x j) N) ^ 2) N
      ≤ W ^ 2 * sum1 (fun j => x j ^ 2) N := by sorry
