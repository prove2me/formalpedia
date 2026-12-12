-- Prove2me | Theorems.hex_a5.hex_38.Thm_HardyCarlemanHilbertOpial_sum1_shift_head
-- name    : HardyCarlemanHilbertOpial.sum1_shift_head
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:40:38.99548+00:00
-- url     : https://prove2.me/theorems/a538f6d6-f740-5a98-ac35-35e218e95e26
-- title:
--   Sum1 shift head (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_shift_head` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1309-L1314

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_shift_head (f : Nat → Int) :
    ∀ m : Nat, sum1 f (m + 1) = f 1 + sum1 (fun k => f (k + 1)) m := by sorry
