-- Prove2me | Theorems.hex_8f.hex_1d.Thm_HardyCarlemanHilbertOpial_opial_1end_left_deficit
-- name    : HardyCarlemanHilbertOpial.opial_1end_left_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T11:01:26.087422+00:00
-- url     : https://prove2.me/theorems/8f1dfdd1-03ca-56a8-86b0-58c0dd57bf66
-- title:
--   Opial 1end left deficit: **Theorem 23** (`opial_1end_left_deficit`):
-- statement:
--   **Theorem 23** (`opial_1end_left_deficit`):
--       Full structural induction for ALL `N : Nat` and arbitrary increments `d : Nat → Int`,
--       proving the exact discrete 1-endpoint left-Opial SOS deficit identity and inequality:
--       `(N - 1) * ∑_{k=1}^N d_k^2 - 2 * ∑_{k=1}^N |x_{k-1}| * |d_k|
--        = 2 * ∑_{k=1}^N (X_{k-1} - |x_{k-1}|) * |d_k| + ∑_{1 ≤ i < j ≤ N} (|d_i| - |d_j|)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.opial_1end_left_deficit` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1046-L1078

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.opial_1end_left_deficit (d : Nat → Int) (N : Nat) :
    ((N : Int) - 1) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => ((sum1 d (k - 1)).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) (k - 1)
            - ((sum1 d (k - 1)).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    2 * sum1 (fun k => ((sum1 d (k - 1)).natAbs : Int) * ((d k).natAbs : Int)) N
      ≤ ((N : Int) - 1) * sum1 (fun k => d k ^ 2) N := by sorry
