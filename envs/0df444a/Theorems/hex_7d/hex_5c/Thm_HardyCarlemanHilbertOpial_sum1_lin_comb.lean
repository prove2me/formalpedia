-- Prove2me | Theorems.hex_7d.hex_5c.Thm_HardyCarlemanHilbertOpial_sum1_lin_comb
-- name    : HardyCarlemanHilbertOpial.sum1_lin_comb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:41:32.343868+00:00
-- url     : https://prove2.me/theorems/7d5c41cb-3ee4-51f2-b5b0-b38d4df9c706
-- title:
--   Sum1 lin comb (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_lin_comb` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1399-L1404

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_lin_comb (c1 c2 : Int) (f g : Nat → Int) :
    ∀ M : Nat, sum1 (fun k => c1 * f k - c2 * g k) M = c1 * sum1 f M - c2 * sum1 g M := by sorry
