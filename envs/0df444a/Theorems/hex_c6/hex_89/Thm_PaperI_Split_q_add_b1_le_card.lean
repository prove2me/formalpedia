-- Prove2me | Theorems.hex_c6.hex_89.Thm_PaperI_Split_q_add_b1_le_card
-- name    : PaperI.Split.q_add_b1_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:50.89668+00:00
-- url     : https://prove2.me/theorems/c689e456-706b-4c50-bce9-c3e4a9ebcc6e
-- title:
--   Split: q add b1 le card
-- statement:
--   `q + b₁ ≤ |I|`: the degree-≥2 and degree-1 independent vertices are disjoint subsets.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L50-L62
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L50-L62

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.q_add_b1_le_card : G.q + G.b1 ≤ Fintype.card G.ι := by sorry
