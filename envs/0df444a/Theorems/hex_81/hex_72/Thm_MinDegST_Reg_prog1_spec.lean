-- Prove2me | Theorems.hex_81.hex_72.Thm_MinDegST_Reg_prog1_spec
-- name    : MinDegST.Reg.prog1_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:19:42.13815+00:00
-- url     : https://prove2.me/theorems/817202c1-02c0-5299-aeb0-52a2c439494f
-- title:
--   Specification of the region program for one molecule given locally
-- statement:
--   Let the input consist of $n$, $k$, the records (name, forest degree, neighbour list) of the nodes of a molecule with root $r$ and the molecule's forest edges, satisfying the consistency hypotheses of the local data. With zeros beyond the input and a value bound $V\ge 200(n+|I|)+2000$, `prog1` terminates within $20000(\lfloor\log\rfloor\text{-size}(n)+2)\cdot size + 20000$ steps and outputs the number of regions followed by the encoded regions, which form a final state of the merging procedure.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Lemma 14.6

import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_5c.hex_df.Def_MinDegST_RegionProgram

namespace MinDegST.Reg

open MinDegST.RAM Function

theorem prog1_spec {V n k r : ℕ} {vs : List ℕ} {pr dep dF : ℕ → ℕ} {nb : ℕ → List ℕ}
    {fs : List (ℕ × ℕ)} {path : ℕ → ℕ → Finset ℕ}
    (h : Local n k vs r pr dep dF nb fs path) (I : List ℕ) (hI : I = input1 n k vs dF nb fs)
    (σ : Regs) (h0 : σ 0 = (I.length : ℤ)) (hseg : Seg σ 1 I) (hzero : ∀ a, I.length < a → σ a = 0)
    (hb : Bounded V σ) (hV : 200 * (n + I.length) + 2000 ≤ V) :
    Runs V prog1 σ (fun t σ' =>
      t ≤ 20000 * (Nat.size n + 2) * lsize vs nb fs + 20000 ∧
      ∃ L : List (List ℕ), (∀ R ∈ L, R.Nodup) ∧ (L.map List.toFinset).Nodup ∧
        Outcome nb path (init vs.toFinset (fun v => dF v ≤ k)) (L.map List.toFinset).toFinset ∧
        (∀ R ∈ L, R ≠ [] ∧ ∀ v ∈ R, v < n) ∧
        σ' 0 = ((L.length :: enc L).length : ℤ) ∧ Seg σ' 1 (L.length :: enc L)) := by sorry

end MinDegST.Reg
