-- Prove2me | Theorems.hex_b9.hex_64.Thm_MinDegST_Chains_parBfs_spec
-- name    : MinDegST.Chains.parBfs_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T21:43:13.377514+00:00
-- url     : https://prove2.me/theorems/b964955b-bb1b-5d58-916d-43a7a53275ac
-- title:
--   Multi-source breadth-first search of the forest
-- statement:
--   `parBfs` completes the breadth-first search of the forest from the molecule sources; the resulting parent codes satisfy the certificate `ParCert`, within $22n+44|\mathrm{forest}|+10$ steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 16.1

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram

set_option autoImplicit false

namespace MinDegST.Chains

open MinDegST.RAM MinDegST.Enc Function

theorem parBfs_spec {V n H lo free : ℕ} {fs ms} {pc : ℕ → ℕ} {po : List ℕ} {σ : Regs}
    (g : PIn n H lo free fs σ σ) (h : PQ n H fs ms pc po σ) (hfs : ∀ e ∈ fs, e.1 < n ∧ e.2 < n)
    (hH : 100 ≤ H) (hlo : H + 18 * n ≤ lo) (hlf : lo ≤ free) (hV : H + 6 * n + free + 10 ≤ V) :
    Runs V parBfs σ (fun t σ' => t ≤ 22 * n + 44 * fs.length + 10 ∧
      (∃ pc' po', ParCert n fs ms pc' po' ∧ (∀ v, pc' v ≤ n + 2) ∧ Arr σ' (H + 2 * n) n pc') ∧
      PFrame n H σ σ') := by sorry

end MinDegST.Chains
