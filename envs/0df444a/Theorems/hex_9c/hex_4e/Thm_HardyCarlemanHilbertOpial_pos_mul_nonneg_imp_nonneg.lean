-- Prove2me | Theorems.hex_9c.hex_4e.Thm_HardyCarlemanHilbertOpial_pos_mul_nonneg_imp_nonneg
-- name    : HardyCarlemanHilbertOpial.pos_mul_nonneg_imp_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:25:01.095102+00:00
-- url     : https://prove2.me/theorems/9c4e0c5b-7e18-50d4-be01-a3797d1682d0
-- title:
--   Pos mul nonneg imp nonneg (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.pos_mul_nonneg_imp_nonneg` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L37-L41

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.pos_mul_nonneg_imp_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by sorry
