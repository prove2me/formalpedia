-- Prove2me | Theorems.hex_8c.hex_d7.Thm_NevoPeevaHallEngine_finSum_eq_of_pointwise
-- name    : NevoPeevaHallEngine.finSum_eq_of_pointwise
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:51:09.059785+00:00
-- url     : https://prove2.me/theorems/8cd76c56-645f-599a-beca-95cad16ea51f
-- title:
--   Fin Sum eq of pointwise (ARR-2026-2JG3PCPJ9X8Y9A8P)
-- statement:
--   Formalized theorem `NevoPeevaHallEngine.finSum_eq_of_pointwise` from **Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine** (`ARR-2026-2JG3PCPJ9X8Y9A8P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L140-L146

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.finSum_eq_of_pointwise :
    ∀ (n : Nat) (f g : Fin n → Int),
      (∀ i : Fin n, f i = g i) → finSum n f = finSum n g := by sorry
