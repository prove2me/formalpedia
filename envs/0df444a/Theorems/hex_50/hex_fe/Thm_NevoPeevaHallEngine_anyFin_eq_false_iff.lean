-- Prove2me | Theorems.hex_50.hex_fe.Thm_NevoPeevaHallEngine_anyFin_eq_false_iff
-- name    : NevoPeevaHallEngine.anyFin_eq_false_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:52:35.642217+00:00
-- url     : https://prove2.me/theorems/50fe893b-e25f-595d-90b2-edb7d49c08cd
-- title:
--   Any Fin eq false iff (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.anyFin_eq_false_iff` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L58-L72

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.anyFin_eq_false_iff (n : Nat) (p : Fin n → Bool) :
    anyFin n p = false ↔ ∀ i : Fin n, p i = false := by sorry
