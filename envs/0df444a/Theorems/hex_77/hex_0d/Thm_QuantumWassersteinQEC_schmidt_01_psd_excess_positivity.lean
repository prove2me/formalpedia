-- Prove2me | Theorems.hex_77.hex_0d.Thm_QuantumWassersteinQEC_schmidt_01_psd_excess_positivity
-- name    : QuantumWassersteinQEC.schmidt_01_psd_excess_positivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:37.483916+00:00
-- url     : https://prove2.me/theorems/770d6718-60e6-571a-b2a2-7430752ab165
-- title:
--   Schmidt 01 psd excess positivity: Exact degree-6 polynomial identity proving `A₂₂ + B₂₂ < q` for ALL `p₀, p₁ > 0`
-- statement:
--   Exact degree-6 polynomial identity proving `A₂₂ + B₂₂ < q` for ALL `p₀, p₁ > 0`
--       in the all-`d` primal proof of Theorem 5.1(b):
--       `(p₀² + 6p₀p₁ + p₁²)(p₀² + 3p₀p₁ + p₁²)² - (p₀³ + 6p₀²p₁ + 6p₀p₁² + p₁³)² = 4 p₀³ p₁³`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.schmidt_01_psd_excess_positivity` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L378-L388

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.schmidt_01_psd_excess_positivity (p0 p1 : Int) :
    (p0 * p0 + 6 * p0 * p1 + p1 * p1) *
    (p0 * p0 + 3 * p0 * p1 + p1 * p1) *
    (p0 * p0 + 3 * p0 * p1 + p1 * p1) -
    (p0 * p0 * p0 + 6 * p0 * p0 * p1 + 6 * p0 * p1 * p1 + p1 * p1 * p1) *
    (p0 * p0 * p0 + 6 * p0 * p0 * p1 + 6 * p0 * p1 * p1 + p1 * p1 * p1) =
    4 * p0 * p0 * p0 * p1 * p1 * p1 := by sorry
