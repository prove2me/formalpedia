-- Prove2me | Theorems.hex_7c.hex_a7.Thm_MinDegST_Chains_mainBfs_spec
-- name    : MinDegST.Chains.mainBfs_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:08.96369+00:00
-- url     : https://prove2.me/theorems/7ca72ffd-b8ff-59fc-a96d-4f3dc448d3b1
-- title:
--   Reverse breadth-first search in the path-encoding graph
-- statement:
--   `mainBfs` runs the reverse breadth-first search to completion from the terminal regions; the final tables satisfy the certificate `Cert`, within $230n+80m+10$ steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem mainBfs_spec {D : Data} {reg pc : ℕ → ℕ} {H lo free V : ℕ}
    (g : Good D reg pc) (L : Layout D H lo free V) {σ : Regs}
    (s : Stat D reg pc H lo free σ) {T : Tab} {ord : List ℕ} (h : BQ D reg pc H T ord σ)
    (two : Two D T ord)
    (cl : ∀ w < D.n, ∀ z ∈ nbr D.es w, Term D reg w z → T.dist (D.n + reg w - 1) ≠ 0) :
    Runs V mainBfs σ (fun t σ' => t ≤ 230 * D.n + 80 * D.es.length + 10 ∧
      (∃ T' ord', BQ D reg pc H T' ord' σ' ∧ Cert D reg pc T' ord') ∧
      SFrame D.n H σ σ') := by sorry

end MinDegST.Chains
