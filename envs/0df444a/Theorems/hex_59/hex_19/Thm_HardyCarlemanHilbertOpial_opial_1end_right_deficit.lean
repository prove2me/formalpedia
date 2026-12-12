-- Prove2me | Theorems.hex_59.hex_19.Thm_HardyCarlemanHilbertOpial_opial_1end_right_deficit
-- name    : HardyCarlemanHilbertOpial.opial_1end_right_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T11:01:04.423309+00:00
-- url     : https://prove2.me/theorems/5919b591-52c1-5c44-84f3-d3abe36f1aa1
-- title:
--   Opial 1end right deficit: **Theorem 22** (`opial_1end_right_deficit`):
-- statement:
--   **Theorem 22** (`opial_1end_right_deficit`):
--       Full structural induction for ALL `N : Nat` and arbitrary increments `d : Nat → Int`
--       (`x_k = ∑_{j=1}^k d_j`, `X_k = ∑_{j=1}^k |d_j|`), proving the exact discrete 1-endpoint
--       right-Opial SOS deficit identity and inequality:
--       `(N + 1) * ∑_{k=1}^N d_k^2 - 2 * ∑_{k=1}^N |x_k| * |d_k|
--        = 2 * ∑_{k=1}^N (X_k - |x_k|) * |d_k| + ∑_{1 ≤ i < j ≤ N} (|d_i| - |d_j|)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.opial_1end_right_deficit` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1011-L1044

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.opial_1end_right_deficit (d : Nat → Int) (N : Nat) :
    ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k => (sum1 (fun j => ((d j).natAbs : Int)) k
            - ((sum1 d k).natAbs : Int)) * ((d k).natAbs : Int)) N
        + sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    2 * sum1 (fun k => ((sum1 d k).natAbs : Int) * ((d k).natAbs : Int)) N
      ≤ ((N : Int) + 1) * sum1 (fun k => d k ^ 2) N := by sorry
