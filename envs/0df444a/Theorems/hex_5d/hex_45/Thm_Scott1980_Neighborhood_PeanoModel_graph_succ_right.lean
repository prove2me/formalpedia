-- Prove2me | Theorems.hex_5d.hex_45.Thm_Scott1980_Neighborhood_PeanoModel_graph_succ_right
-- name    : Scott1980.Neighborhood.PeanoModel.graph_succ_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:30.253644+00:00
-- url     : https://prove2.me/theorems/5d45c6ec-ae4a-5431-8318-55c3a16e967a
-- title:
--   Peano Model: graph succ right
-- statement:
--   **Inversion at a successor (uses 4.5(i)/(ii)).** Anything related to `n⁺` on the left comes
--   from a relation `n r n₀` with right value a successor: `n⁺ r k ⟹ ∃ n₀, n r n₀ ∧ k = n₀#`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L100-L109
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L100-L109

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}

theorem Scott1980.Neighborhood.PeanoModel.graph_succ_right (P : PeanoModel M) (Q : PeanoModel N) {m : M} {k : N}
    (h : Graph P Q (P.succ m) k) : ∃ n, Graph P Q m n ∧ k = Q.succ n := by sorry
