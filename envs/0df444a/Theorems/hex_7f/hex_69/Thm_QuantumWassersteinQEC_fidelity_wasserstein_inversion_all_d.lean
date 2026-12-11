-- Prove2me | Theorems.hex_7f.hex_69.Thm_QuantumWassersteinQEC_fidelity_wasserstein_inversion_all_d
-- name    : QuantumWassersteinQEC.fidelity_wasserstein_inversion_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:47:43.484675+00:00
-- url     : https://prove2.me/theorems/7f69363a-8c55-5e3d-b120-a52284d947b3
-- title:
--   Fidelity wasserstein inversion all d: Exact `ℤ[√2]` certificate for the Fidelity-Wasserstein Inversion Corollary (Corollary 5.2):
-- statement:
--   Exact `ℤ[√2]` certificate for the Fidelity-Wasserstein Inversion Corollary (Corollary 5.2):
--       for every `d ≥ 3`,
--       `d² · ((1 - 1/d) - (1 - (2 - √2)/d)²) = (3 - 2√2)(d - 2) > 0`,
--       proving `W₁(|Φ_d⁺⟩, |01⟩) < W₁(|Φ_d⁺⟩, |00⟩)` for all `d ≥ 3` (with equality at `d = 2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.fidelity_wasserstein_inversion_all_d` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L390-L419

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.fidelity_wasserstein_inversion_all_d (d : Int) (hd : 3 ≤ d) :
    let lhs : QuadInt 2 := ⟨d * (d - 1), 0⟩
    let b   : QuadInt 2 := ⟨d - 2, 1⟩
    let diff := QuadInt.sub lhs (QuadInt.mul b b)
    diff = QuadInt.scale (d - 2) ⟨3, -2⟩ ∧ QuadInt.isPos diff := by sorry
