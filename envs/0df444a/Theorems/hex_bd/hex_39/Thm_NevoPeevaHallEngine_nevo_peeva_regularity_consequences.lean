-- Prove2me | Theorems.hex_bd.hex_39.Thm_NevoPeevaHallEngine_nevo_peeva_regularity_consequences
-- name    : NevoPeevaHallEngine.nevo_peeva_regularity_consequences
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:52:08.432279+00:00
-- url     : https://prove2.me/theorems/bd39855b-b2d8-52eb-9fb2-f391a7583681
-- title:
--   Nevo peeva regularity consequences: Theorem 2.7 (Exact Regularity Consequences with explicit `E ≠ ∅ → R ≥ 2` hypothesis)
-- statement:
--   Theorem 2.7 (Exact Regularity Consequences with explicit `E ≠ ∅ → R ≥ 2` hypothesis).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.nevo_peeva_regularity_consequences` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L841-L858

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.nevo_peeva_regularity_consequences (R q : Nat) (hR : 2 ≤ R) (hq : 1 ≤ q) :
    regPow R q ≤ 2 * q + R - 2 ∧
    (regPow R q = 2 * q + R - 2 ↔ q = 1 ∨ R = 2) ∧
    (q ≤ R - 2 → regPow R (q + 1) = regPow R q + 1) ∧
    (R - 1 ≤ q → regPow R (q + 1) = regPow R q + 2) ∧
    (regPow R 2 = 4 ↔ R ≤ 3) := by sorry
