-- Prove2me | Theorems.hex_ca.hex_cd.Thm_MinDegST_Reg_merge_spec
-- name    : MinDegST.Reg.merge_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:42.06108+00:00
-- url     : https://prove2.me/theorems/cacde623-5a8e-5cf3-b7e9-16c432e1155e
-- title:
--   Specification of the merge subroutine of the region program
-- statement:
--   In a state representing a union-find structure on covered nodes of a rooted tree, together with the queue of covered nodes, let registers 50 and 51 hold covered nodes $x,y$ with $y$ in the adjacency list of $x$. Then `merge` terminates, changing only the union-find cells, the queue and its working registers; the new state represents a union-find structure in which covered nodes remain covered, the queue is extended, equivalent nodes remain equivalent, $x$ and $y$ are equivalent, and the new family of classes is reachable from the old one by merge steps. The running time is bounded by an amortized potential.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.6

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem merge_spec {n H0 k V : ℕ} {T : Finset ℕ} {r : ℕ} {pr dep : ℕ → ℕ}
    {adj : ℕ → List ℕ} {path : ℕ → ℕ → Finset ℕ}
    (g : Inst n H0 V T r pr dep) (hP : IsPathFun T pr path) {σ : Regs}
    (cn : Const n H0 k σ) {cov : Finset ℕ} {up rep sz top : ℕ → ℕ} {qc : List ℕ}
    (u : UF T pr cov up rep sz top) (m : UMem n H0 T pr dep σ cov up sz top qc) {x y : ℕ}
    (hx : x ∈ cov) (hy : y ∈ cov) (hadj : y ∈ adj x)
    (h50 : σ 50 = (x : ℤ)) (h51 : σ 51 = (y : ℤ)) :
    Runs V merge σ (fun t σ' => UFrame n H0 T σ σ' ∧
      ∃ cov' up' rep' sz' top' qc', UF T pr cov' up' rep' sz' top' ∧
        UMem n H0 T pr dep σ' cov' up' sz' top' qc' ∧ cov ⊆ cov' ∧ qc <+: qc' ∧
        (∀ a ∈ cov, ∀ b ∈ cov, rep a = rep b → rep' a = rep' b) ∧ rep' x = rep' y ∧
        Relation.ReflTransGen (Step adj path) (fam cov rep) (fam cov' rep') ∧
        t + mc n * pot T cov' up' ≤ mc n * pot T cov up + mc n) := by sorry

end MinDegST.Reg
