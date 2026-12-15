-- Prove2me | Theorems.hex_4e.hex_fd.Thm_Erdos1182_not_good_of_host
-- name    : Erdos1182.not_good_of_host
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:53.167415+00:00
-- url     : https://prove2.me/theorems/4efd95ff-d671-5feb-933a-5fef953f99cb
-- title:
--   If a triangle-free graph H on 2n - 1 vertices has no copy of G in its complement, then G is not good
-- statement:
--   If a triangle-free graph `H` on `2n - 1` vertices has no copy of `G` in its complement, then `G` is not good.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L318-L328

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.not_good_of_host {n : ℕ} (G : SimpleGraph (Fin n))
    (H : SimpleGraph (Fin (2 * n - 1))) (hH : ¬ (⊤ : SimpleGraph (Fin 3)).IsContained H)
    (hG : ¬ G.IsContained Hᶜ) : ¬ IsTriangleGood G := by sorry
