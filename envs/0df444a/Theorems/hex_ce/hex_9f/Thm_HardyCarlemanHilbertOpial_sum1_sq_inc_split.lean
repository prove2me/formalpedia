-- Prove2me | Theorems.hex_ce.hex_9f.Thm_HardyCarlemanHilbertOpial_sum1_sq_inc_split
-- name    : HardyCarlemanHilbertOpial.sum1_sq_inc_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:44:26.415754+00:00
-- url     : https://prove2.me/theorems/ce9f6473-16e7-50b4-ae49-188fb5f9a819
-- title:
--   Sum1 sq inc split (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_sq_inc_split` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1438-L1455

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_sq_inc_split (y : Nat → Int) :
    ∀ M : Nat,
      sum1 (fun k => (y k - y (k - 1)) ^ 2) M
        = sum1 (fun k => posInc y k ^ 2) M + sum1 (fun k => negInc y k ^ 2) M := by sorry
