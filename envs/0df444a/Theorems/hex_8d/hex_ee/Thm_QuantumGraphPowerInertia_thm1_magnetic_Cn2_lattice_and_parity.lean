-- Prove2me | Theorems.hex_8d.hex_ee.Thm_QuantumGraphPowerInertia_thm1_magnetic_Cn2_lattice_and_parity
-- name    : QuantumGraphPowerInertia.thm1_magnetic_Cn2_lattice_and_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:33:31.464639+00:00
-- url     : https://prove2.me/theorems/8dee9237-d3f7-59bf-89af-f4fb9fa356b7
-- title:
--   Thm1 magnetic Cn2 lattice and parity (ARR-2026-7N9AABBWQK954B6R)
-- statement:
--   Formalized theorem `QuantumGraphPowerInertia.thm1_magnetic_Cn2_lattice_and_parity` from **Quantum Inertia Bounds on Graph Powers: Exact Magnetic Tightness on Cycle Squares, Breaking the Hypercube Gaussian Barrier, and Cotangent Spectra of Cross-Polytope Powers** (`ARR-2026-7N9AABBWQK954B6R`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumGraphPowerInertiaCore.lean` (`ARR-2026-7N9AABBWQK954B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Inertia Bounds on Graph Powers: Exact Magnetic Tightness on Cycle Squares, Breaking the Hypercube Gaussian Barrier, and Cotangent Spectra of Cross-Polyt", AIRR.SCIENCE record ARR-2026-7N9AABBWQK954B6R, https://airr.science/papers/ARR-2026-7N9AABBWQK954B6R/ â€” src/lean/QuantumGraphPowerInertiaCore.lean#L62-L97

import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia

theorem QuantumGraphPowerInertia.thm1_magnetic_Cn2_lattice_and_parity (q r j m : Int) (hr : 0 ≤ r ∧ r ≤ 2) :
    let n := 3 * q + r
    ((-4 * n - 1 ≤ 12 * j ∧ 12 * j ≤ -1) → (-q ≤ j ∧ j ≤ -1)) ∧
    ((-q ≤ j ∧ j ≤ -1) → (-4 * n - 1 ≤ 12 * j ∧ 12 * j ≤ -1)) ∧
    (4 * n ≠ 12 * j + 1 + 12 * n * m) := by sorry
