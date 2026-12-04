-- Prove2me | Theorems.hex_c7.hex_46.Thm_MinDegST_Red_reduce_spec
-- name    : MinDegST.Red.reduce_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T17:28:38.113365+00:00
-- url     : https://prove2.me/theorems/c7468c10-08e5-5188-bd53-dd8587303031
-- title:
--   Specification of the degree-reduction loop
-- statement:
--   Given records for the nodes of the tree $Z$ of nodes reduced when $u$ is reduced, with $Z$ duplicate-free, `reduce` terminates within $32|Z|+10$ steps, writes the swapped-in pairs of the non-slack nodes of $Z$ (in some order of $Z$) to the output buffer, and marks the corresponding forest edges as deleted.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.4

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_23.hex_9b.Def_MinDegST_ReductionProgram

set_option autoImplicit false

namespace MinDegST.Red

open MinDegST.RAM MinDegST.Reg Function

theorem reduce_spec {n H0 V W k u : ℕ} {X Y A dF : ℕ → ℕ}
    {σ : Regs} (P : RedPre n H0 V W k u σ) {Z : List ℕ}
    (hZ : RTree (fun v => dF v ≤ k) X Y u Z) (hZnd : Z.Nodup) (hZn : ∀ z ∈ Z, z < n)
    (hdel : ∀ v < n, σ (W + 3 * n + v) = 0)
    (hdF : ∀ z ∈ Z, σ (H0 + 2 * n + z) = (dF z : ℤ) ∧ dF z ≤ V)
    (hrec : ∀ z ∈ Z, ¬ dF z ≤ k → σ (W + z) = (X z : ℤ) ∧ σ (W + n + z) = (Y z : ℤ) ∧
      σ (W + 2 * n + z) = (A z : ℤ) ∧ X z < n ∧ Y z < n ∧ A z < n) :
    Runs V reduce σ (fun t σ' => t ≤ 32 * Z.length + 10 ∧ RedKeep n W σ σ' ∧
      ∃ D : List ℕ, D.Perm Z ∧
        σ' 22 = ((W + 5 * n + 1 +
          (pairs (adds (fun v => dF v ≤ k) X Y D)).length : ℕ) : ℤ) ∧
        Seg σ' (W + 5 * n + 1) (pairs (adds (fun v => dF v ≤ k) X Y D)) ∧
        ∀ v < n, σ' (W + 3 * n + v) =
          if v ∈ D ∧ ¬ dF v ≤ k then ((A v + 1 : ℕ) : ℤ) else 0) := by sorry

end MinDegST.Red
