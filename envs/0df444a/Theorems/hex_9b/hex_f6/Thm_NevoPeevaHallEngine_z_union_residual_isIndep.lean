-- Prove2me | Theorems.hex_9b.hex_f6.Thm_NevoPeevaHallEngine_z_union_residual_isIndep
-- name    : NevoPeevaHallEngine.z_union_residual_isIndep
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:53:22.62929+00:00
-- url     : https://prove2.me/theorems/9bf65dca-126e-5d06-9c98-7e742235ce11
-- title:
--   Z union residual is Indep: Auxiliary lemma: `z ∪ T` (where `T = W \ N_G[z]`) is independent and extends `z`
-- statement:
--   Auxiliary lemma: `z ∪ T` (where `T = W \ N_G[z]`) is independent and extends `z`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.z_union_residual_isIndep` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L532-L545

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.z_union_residual_isIndep {n : Nat} (G : SimpleGraph n)
    (z W : Fin n → Bool) (hz : IsIndep G z) (hW : IsIndep G W) :
    IsIndep G (fun v => z v || residualPart G z W v) := by sorry
