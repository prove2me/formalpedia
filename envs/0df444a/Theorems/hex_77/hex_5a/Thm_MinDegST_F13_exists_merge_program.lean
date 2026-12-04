-- Prove2me | Theorems.hex_77.hex_5a.Thm_MinDegST_F13_exists_merge_program
-- name    : MinDegST.F13.exists_merge_program
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T18:08:22.822869+00:00
-- url     : https://prove2.me/theorems/775a3ef2-637c-5904-bcf8-8771fdac86ae
-- title:
--   A program that merges two components of a feasible forest
-- statement:
--   There is a program in the structured register-machine language such that, given the input $[n,|es|,es,k,|fs|,fs]$ for data describing the graph, the forest and its rooted components, it terminates within $10^6(\mathrm{size}(n)+2)(n+|es|+|fs|+1)$ steps, and for the recorded region procedures there is an edge of the graph joining two components with both ends in regions such that the output consists of the swapped forest edges and that edge.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 13.2

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem exists_merge_program : ∃ prog13 : Stmt, ∀ (V n k : ℕ) (es fs : List (ℕ × ℕ))
    (Cmp : ℕ → Finset ℕ) (root pr dep : ℕ → ℕ) (path : ℕ → ℕ → Finset ℕ),
    Data n k es fs Cmp root pr dep path → ∀ (I : List ℕ), I = input13 n k es fs →
    ∀ (σ : Regs), σ 0 = (I.length : ℤ) → Seg σ 1 I → (∀ a, I.length < a → σ a = 0) →
    Bounded V σ → 200 * (n + I.length) + 2000 ≤ V →
    Runs V prog13 σ (fun t σ' =>
      t ≤ 1000000 * (Nat.size n + 2) * (n + es.length + fs.length + 1) ∧
      ∃ (X Y A : ℕ → ℕ) (Q : ℕ → Finset (Finset ℕ)),
        (∀ v < n, Hist (eadj es) path pr (MinDegST.Reg.init (Cmp v) (slk k fs)) X Y A (Q (root v)) ∧
          Outcome (eadj es) path (MinDegST.Reg.init (Cmp v) (slk k fs)) (Q (root v))) ∧
        ∃ e ∈ es, e.2 ∉ Cmp e.1 ∧ (∃ R ∈ Q (root e.1), e.1 ∈ R) ∧
          (∃ R ∈ Q (root e.2), e.2 ∈ R) ∧
          ∀ Z1 Z2, RTree (slk k fs) X Y e.1 Z1 → RTree (slk k fs) X Y e.2 Z2 → Z1.Nodup →
            Z2.Nodup → ∃ D1 D2 : List ℕ, D1.Perm Z1 ∧ D2.Perm Z2 ∧
              ∀ out, out = pairs (adds (slk k fs) X Y D1 ++ adds (slk k fs) X Y D2 ++
                  kept (mark (slk k fs) A (D1 ++ D2)) fs ++ [e]) →
                σ' 0 = (out.length : ℤ) ∧ Seg σ' 1 out) := by sorry

end MinDegST.F13
