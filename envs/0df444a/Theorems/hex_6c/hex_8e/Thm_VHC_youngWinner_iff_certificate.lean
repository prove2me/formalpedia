-- Prove2me | Theorems.hex_6c.hex_8e.Thm_VHC_youngWinner_iff_certificate
-- name    : VHC.youngWinner_iff_certificate
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T16:59:12.899154+00:00
-- url     : https://prove2.me/theorems/6c8e7dec-38a9-56aa-86d5-5fc145d0214b
-- title:
--   A single subelectorate certifies a Young winner against all challengers
-- statement:
--   A candidate is a Young winner iff there is a sublist W on which the candidate is a weak Condorcet winner and every sublist supporting any weak Condorcet winner has size at most |W|.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems (AAAI 2019), https://arxiv.org/abs/1811.05438, Theorems 9 and 10. Supporting formalization of the Young upper bounds.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open VHC

theorem VHC.youngWinner_iff_certificate (C : Finset ℕ) (V : List (List ℕ)) (p : ℕ) :
    YoungWinner C V p ↔
      ∃ W : List (List ℕ), W.Sublist V ∧ WeakCondorcet C W p ∧
        ∀ d (U : List (List ℕ)), U.Sublist V → WeakCondorcet C U d → U.length ≤ W.length := by sorry
