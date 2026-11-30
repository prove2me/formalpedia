-- Prove2me | Theorems.hex_bc.hex_fb.Thm_PaperI_Split_one_le_p_of_one_le_b1
-- name    : PaperI.Split.one_le_p_of_one_le_b1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:48:58.762042+00:00
-- url     : https://prove2.me/theorems/bcfbd907-dce6-4591-9aea-1c596dd2f12f
-- title:
--   Split: one le p of one le b1
-- statement:
--   A degree-one independent vertex forces the clique to be nonempty: `1 ≤ b₁ → 1 ≤ p`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L65-L71
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L65-L71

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

theorem PaperI.Split.one_le_p_of_one_le_b1 : 1 ≤ G.b1 → 1 ≤ G.p := by sorry
