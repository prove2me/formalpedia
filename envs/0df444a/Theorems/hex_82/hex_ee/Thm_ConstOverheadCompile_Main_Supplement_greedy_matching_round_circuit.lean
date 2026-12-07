-- Prove2me | Theorems.hex_82.hex_ee.Thm_ConstOverheadCompile_Main_Supplement_greedy_matching_round_circuit
-- name    : ConstOverheadCompile.Main.Supplement.greedy_matching_round_circuit
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-07T08:35:37.645487+00:00
-- url     : https://prove2.me/theorems/82eecb77-27fb-5b10-9ac4-d680e7a066f4
-- title:
--   Lossless-expander compaction — linear-size greedy matching round circuit
-- statement:
--   One simultaneous greedy matching round in a biregular bipartite multigraph of left degree 13 and right degree 78 can be computed by a circuit of size $O(r)$, where the left side has $6r$ vertices and the right side has $r$. Each input bit marks a left vertex. The output has one bit per labeled outgoing edge. It selects exactly the lowest-numbered eligible port of every marked vertex that has an eligible port. A port is eligible when its endpoint is incident to exactly that one marked edge. All selected edges are therefore mutually vertex-disjoint, and the matching decisions depend only on the marker bits.
-- source:
--   Supporting lemma for the sparse parity mask proof; expander parameters from SATotalCoeffLB.L15.lossless_expander_exists.

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms
open AppendixModels in
theorem greedy_matching_round_circuit :
    ∃ C : ℕ, ∀ (r : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r),
      (∀ y : Fin r,
        ((Finset.univ : Finset (Fin (6*r) × Fin 13)).filter (fun f => nbr f.1 f.2 = y)).card = 78) →
      ∃ c : BoolCircuit (6*r) ((6*r)*13), c.size ≤ C*r ∧
        ∀ (x : Qubits (6*r)) (e : Fin (6*r) × Fin 13),
          c.eval x (finProdFinEquiv e) = true ↔
            (x e.1 = true ∧ ∀ f : Fin (6*r) × Fin 13,
              nbr f.1 f.2 = nbr e.1 e.2 → x f.1 = true → f = e) ∧
            ∀ p : Fin 13, p < e.2 →
              ¬(x e.1 = true ∧ ∀ f : Fin (6*r) × Fin 13,
                nbr f.1 f.2 = nbr e.1 p → x f.1 = true → f = (e.1,p)) := by sorry
end ConstOverheadCompile.Main.Supplement
