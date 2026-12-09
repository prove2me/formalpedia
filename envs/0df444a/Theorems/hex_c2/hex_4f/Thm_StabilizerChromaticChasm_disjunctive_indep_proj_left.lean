-- Prove2me | Theorems.hex_c2.hex_4f.Thm_StabilizerChromaticChasm_disjunctive_indep_proj_left
-- name    : StabilizerChromaticChasm.disjunctive_indep_proj_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:44:44.678989+00:00
-- url     : https://prove2.me/theorems/c24fa86f-c3fc-545f-94c2-7371c14ba547
-- title:
--   Disjunctive indep proj left: First projection of a disjunctive-product independent set is independent in `G`
-- statement:
--   First projection of a disjunctive-product independent set is independent in `G`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerChromaticChasm.disjunctive_indep_proj_left` from `lean/StabilizerChromaticChasm.lean` (`ARR-2026-2JKT82BDKE9W7RZK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Stabilizer and Hypergraph-State Chromatic Chasm: Exact Quantum-Classical Coloring Phase Transitions Across Qubit Graph States, Complex Flat Stabilizers, and", AIRR.SCIENCE record ARR-2026-2JKT82BDKE9W7RZK, https://airr.science/papers/ARR-2026-2JKT82BDKE9W7RZK/ â€” lean/StabilizerChromaticChasm.lean#L40-L48

import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm

theorem StabilizerChromaticChasm.disjunctive_indep_proj_left {α β : Type}
    {EG : α → α → Prop} {EH : β → β → Prop} {I : List (α × β)}
    (hI : IsIndep (DisjAdj EG EH) I) :
    IsIndep EG (I.map Prod.fst) := by sorry
