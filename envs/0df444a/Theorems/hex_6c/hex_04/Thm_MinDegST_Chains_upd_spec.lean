-- Prove2me | Theorems.hex_6c.hex_04.Thm_MinDegST_Chains_upd_spec
-- name    : MinDegST.Chains.upd_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:09.342437+00:00
-- url     : https://prove2.me/theorems/6c0418af-1caf-584c-a7db-876070656019
-- title:
--   Relaxing one parent in the reverse search
-- statement:
--   `upd` relaxes the parent of one node at the current distance: it keeps the queue invariant, only appends to the queue, gives the parent a distance of at most $d$, and takes at most 24 steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem upd_spec {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}
    (g : Good D reg pc) (L : Layout D H lo free V) {σ0 σ : Regs}
    (s : Stat D reg pc H lo free σ0) (fr : SFrame D.n H σ0 σ) {T : Tab} {ord : List ℕ}
    (h : BQ D reg pc H T ord σ) {m c d : ℕ} (hm : m < ord.length) (hd : d = T.dist ord[m] + 1)
    (hmax : ∀ o ∈ ord, T.dist o ≤ d) (hc : c < D.n) (h79 : σ 79 = (c : ℤ)) (h76 : σ 76 = (d : ℤ))
    (hobj : obj D.n reg c = ord[m]) :
    Runs V upd σ (fun t σ' => t ≤ 24 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ (∃ ext, ord' = ord ++ ext) ∧ Mono T T' ∧
        (∀ o ∈ ord', T'.dist o ≤ d) ∧
        (∀ X, pc c = X + 2 → reg X = 0 → T'.dist X ≠ 0 ∧ T'.dist X ≤ d)) ∧
      UFr D.n H σ σ') := by sorry

end MinDegST.Chains
