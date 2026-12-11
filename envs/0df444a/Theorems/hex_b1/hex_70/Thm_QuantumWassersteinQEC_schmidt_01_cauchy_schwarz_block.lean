-- Prove2me | Theorems.hex_b1.hex_70.Thm_QuantumWassersteinQEC_schmidt_01_cauchy_schwarz_block
-- name    : QuantumWassersteinQEC.schmidt_01_cauchy_schwarz_block
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:31.773055+00:00
-- url     : https://prove2.me/theorems/b170d9dd-2708-5e9a-aeab-ba6d83103a9d
-- title:
--   Schmidt 01 cauchy schwarz block: Exact polynomial certificate for the `2×2` dual block in Theorem 5.1(b):
-- statement:
--   Exact polynomial certificate for the `2×2` dual block in Theorem 5.1(b):
--       for `p₀ > 0, p₁ > 0` and `4 r² = (p₀ + p₁)² + 4 p₀ p₁`, we have
--       `0 < (p₀ + p₁)² < 4 r²`, proving `c = (p₀ + p₁)/(2r) ∈ (0, 1)` strictly and `(c/2)² + x² = 1/4`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.schmidt_01_cauchy_schwarz_block` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L362-L376

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.schmidt_01_cauchy_schwarz_block (p0 p1 r2 : Int)
    (hp0 : 0 < p0) (hp1 : 0 < p1)
    (hr : 4 * r2 = (p0 + p1) * (p0 + p1) + 4 * p0 * p1) :
    0 < (p0 + p1) * (p0 + p1) ∧
    (p0 + p1) * (p0 + p1) < 4 * r2 := by sorry
