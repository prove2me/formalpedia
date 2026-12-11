-- Prove2me | Theorems.hex_c9.hex_e1.Thm_QuantumKExtendibility_listSum_cons
-- name    : QuantumKExtendibility.listSum_cons
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:24:29.889478+00:00
-- url     : https://prove2.me/theorems/c9e195b3-76a6-5fff-a0c9-f2f32e9e194f
-- title:
--   List Sum cons (ARR-2026-22A49K073S94EVV0)
-- statement:
--   Formalized theorem `QuantumKExtendibility.listSum_cons` from **Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separations, and Channel Thresholds** (`ARR-2026-22A49K073S94EVV0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumKExtendibility.lean` (`ARR-2026-22A49K073S94EVV0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum k-Extendibility Geometry: Pure-State Fidelity and Multi-Phase Robustness Diagrams, Second-Order Trace-Distance Transitions, Bose-Symmetric Separat", AIRR.SCIENCE record ARR-2026-22A49K073S94EVV0, https://airr.science/papers/ARR-2026-22A49K073S94EVV0/ — src/lean/QuantumKExtendibility.lean#L23-L38

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem QuantumKExtendibility.listSum_cons (a : Int) (xs : List Int) :
    listSum (a :: xs) = a + listSum xs := by sorry
