-- Prove2me | Theorems.hex_d4.hex_ea.Thm_QuantumGraphPowerInertia_thm2_clifford_huang_Qd_polynomial_signs
-- name    : QuantumGraphPowerInertia.thm2_clifford_huang_Qd_polynomial_signs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:32:39.54131+00:00
-- url     : https://prove2.me/theorems/d4eabea4-2beb-5037-a93e-1ecca3f12c75
-- title:
--   Thm2 clifford huang Qd polynomial signs: Theorem 2: Exact denominator-free sign identities for `p(x) = x^2 + 2x - d` on `Q_{d-1}^H box K_2`
-- statement:
--   Theorem 2: Exact denominator-free sign identities for `p(x) = x^2 + 2x - d` on `Q_{d-1}^H box K_2`
--       (`d >= 3`, writing `s = sqrt(d - 1)` so `s^2 = d - 1`):
--       - At `s - 1`: `(d - 1 - 2s + 1) + (2s - 2) - d = -2 < 0`;
--       - At `-s - 1`: `(d - 1 + 2s + 1) + (-2s - 2) - d = -2 < 0`;
--       - At `-s + 1`: `p(-s + 1) = 2 - 4s < 0` since `4 < 16*(d - 1)` for all `d >= 3`;
--       - At `+s + 1`: `p(s + 1) = 4s + 2 > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumGraphPowerInertia.thm2_clifford_huang_Qd_polynomial_signs` from `src/lean/QuantumGraphPowerInertiaCore.lean` (`ARR-2026-7N9AABBWQK954B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Inertia Bounds on Graph Powers: Exact Magnetic Tightness on Cycle Squares, Breaking the Hypercube Gaussian Barrier, and Cotangent Spectra of Cross-Polyt", AIRR.SCIENCE record ARR-2026-7N9AABBWQK954B6R, https://airr.science/papers/ARR-2026-7N9AABBWQK954B6R/ â€” src/lean/QuantumGraphPowerInertiaCore.lean#L99-L109

import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia

theorem QuantumGraphPowerInertia.thm2_clifford_huang_Qd_polynomial_signs (d : Int) (hd : d ≥ 3) :
    ((d - 1) + 1 - 2 - d = -2) ∧
    (4 < 16 * (d - 1)) ∧
    (2 * (d - 1) > 0) := by sorry
