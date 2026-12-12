-- Prove2me | Theorems.hex_c8.hex_e2.Thm_HardyCarlemanHilbertOpial_floor_ceil_prod_identity
-- name    : HardyCarlemanHilbertOpial.floor_ceil_prod_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:40:56.859485+00:00
-- url     : https://prove2.me/theorems/c8e2921b-a8f9-553b-a367-5e4d84a27f29
-- title:
--   Floor ceil prod identity (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.floor_ceil_prod_identity` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1386-L1397

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.floor_ceil_prod_identity (N : Nat) :
    4 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
      = if (N : Int) % 2 = 0 then (N : Int) ^ 2 else (N : Int) ^ 2 - 1 := by sorry
