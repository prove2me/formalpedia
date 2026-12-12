-- Prove2me | Theorems.hex_8c.hex_7e.Thm_HardyCarlemanHilbertOpial_opial_1end_midpoint_deficit
-- name    : HardyCarlemanHilbertOpial.opial_1end_midpoint_deficit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T11:02:01.4845+00:00
-- url     : https://prove2.me/theorems/8c7e94c8-0e92-5776-b2ce-edc84dca5af0
-- title:
--   Opial 1end midpoint deficit: **Theorem 24** (`opial_1end_midpoint_deficit`):
-- statement:
--   **Theorem 24** (`opial_1end_midpoint_deficit`):
--       Exact 1-endpoint symmetric midpoint Opial SOS deficit identity AND inequality for ALL
--       `N : Nat` and arbitrary `d : Nat → Int`, obtained by summing Theorems 22 and 23:
--       `2*N * ∑_{k=1}^N d_k^2 - 2 * ∑_{k=1}^N (|x_{k-1}| + |x_k|) * |d_k|
--        = 2 * ∑_{k=1}^N ((X_{k-1} + X_k) - (|x_{k-1}| + |x_k|)) * |d_k|
--          + 2 * ∑_{1 ≤ i < j ≤ N} (|d_i| - |d_j|)^2 ≥ 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HardyCarlemanHilbertOpial.opial_1end_midpoint_deficit` from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1080-L1118

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.opial_1end_midpoint_deficit (d : Nat → Int) (N : Nat) :
    2 * (N : Int) * sum1 (fun k => d k ^ 2) N
        - 2 * sum1 (fun k => (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int))
              * ((d k).natAbs : Int)) N
      = 2 * sum1 (fun k =>
          ((sum1 (fun j => ((d j).natAbs : Int)) (k - 1) + sum1 (fun j => ((d j).natAbs : Int)) k)
            - (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int)))
          * ((d k).natAbs : Int)) N
        + 2 * sumPairs (fun i j => (((d i).natAbs : Int) - ((d j).natAbs : Int)) ^ 2) N ∧
    sum1 (fun k => (((sum1 d (k - 1)).natAbs : Int) + ((sum1 d k).natAbs : Int))
        * ((d k).natAbs : Int)) N
      ≤ (N : Int) * sum1 (fun k => d k ^ 2) N := by sorry
