-- Prove2me | Theorems.hex_a0.hex_ab.Thm_MinDegST_AddOne_theorem_13_1_total
-- name    : MinDegST.AddOne.theorem_13_1_total
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:10.480532+00:00
-- url     : https://prove2.me/theorems/a0ab4151-edd6-5f71-a27a-b455f2d884b9
-- title:
--   Theorem 13.1 with halting on every threshold
-- statement:
--   A strengthening of the mission's Theorem 13.1, not stated in the paper. The same deterministic program stays word-bounded and halts within the same time bound $K_\varepsilon m n^\varepsilon+K_\varepsilon$ for every threshold $k<n$, also when the graph has no spanning tree of maximum degree at most $k$; the progress guarantee $f-f'\ge cf^2/n$ on its output is claimed only when such a tree exists. The extra clause is what a search for the unknown optimum degree needs: the paper treats the optimum as known.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine

namespace MinDegST.AddOne

theorem theorem_13_1_total :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (c : ℝ), Deterministic P ∧ 0 < c ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
          WordBounded P (encForestInput n es k fs) width (n + es.length)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
          (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
          G.Connected → IsEdgeListOf G es → k < n →
          IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
            HaltsWithin P (encForestInput n es k fs)
              (K * (es.length : ℝ) * (n : ℝ) ^ ε + K)
              (fun out => HasSpanningTreeLE G k → ∃ F' : SimpleGraph (Fin n), EncodesEdges out F' ∧
                IsForestOf G F' ∧ Feasible k F' ∧
                c * (numComponents F : ℝ) ^ 2 / n ≤
                  (numComponents F : ℝ) - (numComponents F' : ℝ)) := by sorry

end MinDegST.AddOne
