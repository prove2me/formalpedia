-- Prove2me | Theorems.hex_93.hex_00.Thm_MinDegST_Red_rprocess_spec
-- name    : MinDegST.Red.rprocess_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:37.365677+00:00
-- url     : https://prove2.me/theorems/9300d0e7-03f3-5f4c-8450-4bb4021b4e6b
-- title:
--   Specification of the recording region procedure
-- statement:
--   Given the static memory of a molecule, a union-find state for a family of classes reachable by the merge procedure, and the record bases, `rprocess` terminates within $\sum_{v\in T}pw(v)+2|T|\,mc(n)+5$ steps, changes only the union-find cells, the cover queue, the record arrays and its working registers, and reaches a final state of the merging procedure whose newly covered nodes carry records of the merge step that covered them.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.4

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem rprocess_spec {n H0 V k j lo hi : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    {adj fl : ℕ → List ℕ} {dF : ℕ → ℕ} {path : ℕ → ℕ → Finset ℕ}
    {W : ℕ} (hiW : hi ≤ W) (M : Mol n H0 V k j lo hi T r pr dep adj fl dF path) {σ : Regs}
    (S : Stat n H0 k j lo hi T adj fl dF σ)
    (hst : ∀ v < n, σ (H0 + 3 * n + v) = (j : ℤ) ↔ v ∈ T) {Q0 : Finset (Finset ℕ)}
    {cov0 : Finset ℕ} {up0 rep0 sz0 top0 : ℕ → ℕ} {qc0 : List ℕ}
    (P0 : PState n H0 T pr dep adj path Q0 σ cov0 up0 rep0 sz0 top0 qc0) (wr : WReg n H0 V W σ)
    (hist0 : HistM adj path pr Q0 n W σ cov0 rep0) :
    Runs V rprocess σ (fun t σ' => t ≤ (∑ v ∈ T, pw n adj v) + 2 * T.card * mc n + 5 ∧
      RPFrame n H0 W T σ σ' ∧ ∃ cov up rep sz top qc,
        PState n H0 T pr dep adj path Q0 σ' cov up rep sz top qc ∧
        Outcome adj path Q0 (fam cov rep) ∧ HistM adj path pr Q0 n W σ' cov rep) := by sorry

end MinDegST.Red
