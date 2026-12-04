-- Prove2me | Theorems.hex_60.hex_92.Thm_VHC_YoungControl_graphElection_auxiliary_cap
-- name    : VHC.YoungControl.graphElection_auxiliary_cap
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:23:53.330494+00:00
-- url     : https://prove2.me/theorems/60920ed0-9bbd-53a6-9369-daaa1880c4c7
-- title:
--   All auxiliary candidates have Young score at most two after voter control
-- statement:
--   In the explicit graph-election construction, for every auxiliary candidate d, every subelectorate of all potential voters on which d is a weak Condorcet winner has at most two voters. The result applies uniformly after arbitrary voter additions and deletions.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.graphElection_auxiliary_cap (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    let (C,R,A,_,_) := graphElection V U E k v
    ∀ d ∈ C.toFinset, d ≠ 0 → d ≠ 1 → ∀ W, W.Sublist (R++A) →
      WeakCondorcet C.toFinset W d → W.length ≤ 2 := by sorry
