-- Prove2me | Theorems.hex_7c.hex_5a.Thm_HardyCarlemanHilbertOpial_abs_sum1_le_sum1_abs
-- name    : HardyCarlemanHilbertOpial.abs_sum1_le_sum1_abs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:57:59.131878+00:00
-- url     : https://prove2.me/theorems/7c5ab04e-01df-520f-a61d-a1077e648287
-- title:
--   Abs sum1 le sum1 abs (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.abs_sum1_le_sum1_abs` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L984-L991

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.abs_sum1_le_sum1_abs (d : Nat → Int) :
    ∀ k : Nat, ((sum1 d k).natAbs : Int) ≤ sum1 (fun j => ((d j).natAbs : Int)) k := by sorry
