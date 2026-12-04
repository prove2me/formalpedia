-- Prove2me | Theorems.hex_a8.hex_b3.Thm_VHC_YoungControl_selected_contender_criterion
-- name    : VHC.YoungControl.selected_contender_criterion
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T21:25:46.09994+00:00
-- url     : https://prove2.me/theorems/a8b34894-6627-5676-9e2a-92573e298421
-- title:
--   Exact weak Condorcet conditions for the two contenders after cloning
-- statement:
--   In an arbitrarily rotated and selected subelectorate of the graph gadget, contender 0 or 1 weakly wins exactly when the vertex and supporter counts agree, the number of selected vertices hitting each test is at most the number of special supporters, and, for contender 0, no selected vertex is marked bad. Holds for arbitrary test sets, multiplicities, and positive clone block size.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.selected_contender_criterion (tests : List (List ℕ)) (bad : ℕ → Bool)
    (S : List Bool) (A : List ℕ) (N c : ℕ) (rows : List (List ℕ × ℕ))
    (hN : 0 < N) (hc : c < 2)
    (hrows : rows.map Prod.fst = S.map (supportBallot tests.length) ++
      A.map (fun u => vertexBallot tests (bad u) u)) :
    WeakCondorcet ((List.range (5+tests.length)).flatMap (cloneBlock N 0)).toFinset
      (rows.map (fun r => r.1.flatMap (cloneBlock N r.2))) c ↔
      S.length = A.length ∧ (c = 0 → (A.filter bad).length = 0) ∧
      ∀ i < tests.length, (A.filter (fun u => (tests.getD i []).contains u)).length ≤
        (S.filter id).length := by sorry
