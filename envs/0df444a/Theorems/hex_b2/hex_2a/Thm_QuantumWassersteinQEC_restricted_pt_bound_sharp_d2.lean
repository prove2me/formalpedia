-- Prove2me | Theorems.hex_b2.hex_2a.Thm_QuantumWassersteinQEC_restricted_pt_bound_sharp_d2
-- name    : QuantumWassersteinQEC.restricted_pt_bound_sharp_d2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:48:12.961437+00:00
-- url     : https://prove2.me/theorems/b22aa1a1-3a7a-5ea1-922e-ebd9a724e4fa
-- title:
--   Restricted pt bound sharp d2: Exact sharpness and separation of the restricted partial-transpose bound (Corollary 6.3):
-- statement:
--   Exact sharpness and separation of the restricted partial-transpose bound (Corollary 6.3):
--       for every `d ≥ 2`, `d - 1 < d` strictly improves the unrestricted bound `d`,
--       at `d = 2` we have `d - 1 = 1 = cot(π/4)`, and for every `d ≥ 3`, `d / 2 < d - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.restricted_pt_bound_sharp_d2` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L464-L469

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.restricted_pt_bound_sharp_d2 (d : Int) (hd : 2 ≤ d) :
    1 ≤ d - 1 ∧ d - 1 < d ∧ (2 - 1 : Int) = 1 ∧ (3 ≤ d → d < 2 * (d - 1)) := by sorry
