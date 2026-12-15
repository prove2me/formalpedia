-- Prove2me | Theorems.hex_9e.hex_5b.Thm_Erdos1182_F_lt_of_not_good
-- name    : Erdos1182.F_lt_of_not_good
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:57:04.196427+00:00
-- url     : https://prove2.me/theorems/9e5bd3de-c302-5fe6-b7ad-87ccb22147a2
-- title:
--   A connected graph that is not good bounds F from above
-- statement:
--   A connected graph that is not good bounds `F` from above.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L330-L345

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.F_lt_of_not_good {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (hbad : ¬ IsTriangleGood G) : F n < G.edgeSet.ncard := by sorry
