-- Prove2me | Theorems.hex_a0.hex_91.Thm_HardyCarlemanHilbertOpial_sum1_add_mul
-- name    : HardyCarlemanHilbertOpial.sum1_add_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:39:48.639481+00:00
-- url     : https://prove2.me/theorems/a0914d39-227f-50fb-935d-a587cb35a84d
-- title:
--   Sum1 add mul (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_add_mul` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1002-L1009

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_add_mul (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k + v k) * w k) N
        = sum1 (fun k => u k * w k) N + sum1 (fun k => v k * w k) N := by sorry
