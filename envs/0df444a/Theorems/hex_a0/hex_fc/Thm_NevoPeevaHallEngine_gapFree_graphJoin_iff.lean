-- Prove2me | Theorems.hex_a0.hex_fc.Thm_NevoPeevaHallEngine_gapFree_graphJoin_iff
-- name    : NevoPeevaHallEngine.gapFree_graphJoin_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T03:51:20.833119+00:00
-- url     : https://prove2.me/theorems/a0fc4a39-61b2-519d-98d0-0f02e70f6402
-- title:
--   Gap Free graph Join iff: Theorem 2.1b: Graph join preserves gap-freeness (`G1 * G2` is gap-free iff both `G1` and `G2` are)
-- statement:
--   Theorem 2.1b: Graph join preserves gap-freeness (`G1 * G2` is gap-free iff both `G1` and `G2` are).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NevoPeevaHallEngine.gapFree_graphJoin_iff` from `lean/NevoPeevaHallEngine.lean` (`ARR-2026-2JG3PCPJ9X8Y9A8P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Characteristic Dependence, Sharp 12-Vertex Icosahedral Rigidity, and Arbitrary-Graph Lean 4 Mechanization of the Nevo-Peeva Hall-Filtration Engine", AIRR.SCIENCE record ARR-2026-2JG3PCPJ9X8Y9A8P, https://airr.science/papers/ARR-2026-2JG3PCPJ9X8Y9A8P/ (DOI: 10.5281/zenodo.24644608) — lean/NevoPeevaHallEngine.lean#L274-L345

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem NevoPeevaHallEngine.gapFree_graphJoin_iff {n1 n2 : Nat} (G1 : SimpleGraph n1) (G2 : SimpleGraph n2) :
    IsGapFree (graphJoin G1 G2) ↔ IsGapFree G1 ∧ IsGapFree G2 := by sorry
