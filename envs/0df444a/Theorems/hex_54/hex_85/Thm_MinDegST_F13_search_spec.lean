-- Prove2me | Theorems.hex_54.hex_85.Thm_MinDegST_F13_search_spec
-- name    : MinDegST.F13.search_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T18:08:18.03922+00:00
-- url     : https://prove2.me/theorems/54851580-1c9c-579c-b126-a6634e73e4fb
-- title:
--   Specification of the search for an edge joining two components
-- statement:
--   If some edge of the list satisfies the predicate `GoodE` for the component stamps and cover marks held in memory, `search` terminates within $40|es|+10$ steps and returns the endpoints of such an edge in registers 150 and 151.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 13.2

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem search_spec {n V H0 P : ℕ} {es : List (ℕ × ℕ)} {st : ℕ → ℕ} {u : ℕ → ℤ} {σ : Regs}
    (S : SPre n V H0 P es st u σ) (h132 : σ 132 = (P : ℤ)) (h133 : σ 133 = (es.length : ℤ))
    (ex : ∃ e ∈ es, GoodE st u e) :
    Runs V search σ (fun t σ' => t ≤ 40 * es.length + 10 ∧ SKeep σ σ' ∧
      ∃ e ∈ es, GoodE st u e ∧ σ' 150 = (e.1 : ℤ) ∧ σ' 151 = (e.2 : ℤ)) := by sorry

end MinDegST.F13
