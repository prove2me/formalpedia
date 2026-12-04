-- Prove2me | Theorems.hex_6d.hex_9e.Thm_MinDegST_F13_out13_spec
-- name    : MinDegST.F13.out13_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T18:08:26.359798+00:00
-- url     : https://prove2.me/theorems/6d9eebef-84e7-5ce0-acb3-c6f111d23b6a
-- title:
--   Specification of the output phase of the component-merging program
-- statement:
--   Given records for the nodes of the expansion trees $Z_1$, $Z_2$ of the two endpoints $a,b$, with $Z_1$ followed by $Z_2$ duplicate-free, `out13` terminates within $32(|Z_1|+|Z_2|)+30|fs|+40$ steps and writes the swapped-in pairs of both trees, the forest edges not deleted, and the edge $(a,b)$.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 13.2

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5b.hex_98.Def_MinDegST_ForestProgram

set_option autoImplicit false

namespace MinDegST.F13

open MinDegST.RAM MinDegST.Reg MinDegST.Red Function

theorem out13_spec {n H0 V W k : ℕ} {X Y A : ℕ → ℕ}
    {P a b : ℕ} {fs : List (ℕ × ℕ)} {σ : Regs}
    (O : OPre n H0 V W k P a b X Y A fs σ) {Z1 Z2 : List ℕ}
    (hZ1 : RTree (fun v => (eadj fs v).length ≤ k) X Y a Z1)
    (hZ2 : RTree (fun v => (eadj fs v).length ≤ k) X Y b Z2)
    (hnd : (Z1 ++ Z2).Nodup) (hZn : ∀ z ∈ Z1 ++ Z2, z < n)
    (hrec : ∀ z ∈ Z1 ++ Z2, ¬ (eadj fs z).length ≤ k → σ (W + z) = (X z : ℤ) ∧
      σ (W + n + z) = (Y z : ℤ) ∧ σ (W + 2 * n + z) = (A z : ℤ) ∧ X z < n ∧ Y z < n ∧ A z < n)
    (hdeg : ∀ z, (eadj fs z).length ≤ V) :
    Runs V out13 σ (fun t σ' => t ≤ 32 * (Z1.length + Z2.length) + 30 * fs.length + 40 ∧
      ∃ D1 D2 : List ℕ, D1.Perm Z1 ∧ D2.Perm Z2 ∧
        ∀ out, out = pairs (adds (fun v => (eadj fs v).length ≤ k) X Y D1 ++
            adds (fun v => (eadj fs v).length ≤ k) X Y D2 ++
            kept (mark (fun v => (eadj fs v).length ≤ k) A (D1 ++ D2)) fs ++ [(a, b)]) →
          σ' 1 = ((W + 5 * n : ℕ) : ℤ) ∧ σ' (W + 5 * n) = (out.length : ℤ) ∧
          Seg σ' (W + 5 * n + 1) out ∧ out.length ≤ 2 * n + 2 * fs.length + 2) := by sorry

end MinDegST.F13
