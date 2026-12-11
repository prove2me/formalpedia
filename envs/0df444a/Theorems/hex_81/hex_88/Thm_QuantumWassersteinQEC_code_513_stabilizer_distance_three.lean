-- Prove2me | Theorems.hex_81.hex_88.Thm_QuantumWassersteinQEC_code_513_stabilizer_distance_three
-- name    : QuantumWassersteinQEC.code_513_stabilizer_distance_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:46:12.181333+00:00
-- url     : https://prove2.me/theorems/8188d78b-cda4-59bd-a0e9-8816e5bfbea5
-- title:
--   Code 513 stabilizer distance three: Exact `𝔽₂`-symplectic certificate for `[[5,1,3]]`:
-- statement:
--   Exact `𝔽₂`-symplectic certificate for `[[5,1,3]]`:
--       all 4 generators pairwise commute, and every 5-qubit Pauli of weight `1` or `2`
--       has a nonzero syndrome, certifying Knill-Laflamme distance `δ = 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumWassersteinQEC.code_513_stabilizer_distance_three` from `src/lean/QuantumWassersteinQEC.lean` (`ARR-2026-3GCNVM2FFH8Q888V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean#L182-L193

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem QuantumWassersteinQEC.code_513_stabilizer_distance_three :
    gens513.all (fun g1 => gens513.all (fun g2 => sympInner 5 g1.1 g1.2 g2.1 g2.2 == 0)) = true ∧
    (List.range 32).all (fun x =>
      (List.range 32).all (fun z =>
        let w := pauliWeight 5 x z
        if w == 1 || w == 2 then
          gens513.any (fun g => sympInner 5 x z g.1 g.2 == 1)
        else true)) = true := by sorry
