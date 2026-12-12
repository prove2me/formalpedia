-- Prove2me | Theorems.hex_76.hex_60.Thm_HardyCarlemanHilbertOpial_opial_2end_sharp_midpoint_theorem
-- name    : HardyCarlemanHilbertOpial.opial_2end_sharp_midpoint_theorem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T11:02:20.575752+00:00
-- url     : https://prove2.me/theorems/76604428-c315-5c45-ba18-8a1006384540
-- title:
--   Opial 2end sharp midpoint theorem: **Theorem 26** (`opial_2end_sharp_midpoint_theorem`):
-- statement:
--   **Theorem 26** (`opial_2end_sharp_midpoint_theorem`):
--       Flagship sharp two-endpoint discrete symmetric-midpoint Opial inequality for EVERY integer
--       `N ≥ 2` (BOTH even AND odd!) and EVERY sequence `x : Nat → Int` with `x 0 = 0` and `x N = 0`:
--       `N * ∑_{k=1}^N (|x_{k-1}| + |x_k|) * |x_k - x_{k-1}|
--         ≤ 2 * ⌊N/2⌋ * ⌈N/2⌉ * ∑_{k=1}^N (x_k - x_{k-1})^2`,
--       with sharp constant `⌊N/2⌋⌈N/2⌉ / N = N/4` (even `N`) and `(N^2 - 1)/(4N)` (odd `N`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.opial_2end_sharp_midpoint_theorem` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1457-L1580

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.opial_2end_sharp_midpoint_theorem (x : Nat → Int) (N : Nat) (hN : 2 ≤ N)
    (hx0 : x 0 = 0) (hxN : x N = 0) :
    (N : Int) * sum1 (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
        * ((x k - x (k - 1)).natAbs : Int)) N
      ≤ 2 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
          * sum1 (fun k => (x k - x (k - 1)) ^ 2) N := by sorry
