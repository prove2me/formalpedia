-- Prove2me | Theorems.hex_4c.hex_65.Thm_PaperI_Split_load_fubini
-- name    : PaperI.Split.load_fubini
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:15.837993+00:00
-- url     : https://prove2.me/theorems/4c651c6b-fc7e-4503-9207-94ca057e38c7
-- title:
--   Split: load fubini
-- statement:
--   Fubini step: swap summation over clique edges and vertices; each vertex `v` contributes
--       `C(d_v,2)/(d_v−1)`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L161-L168
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L161-L168

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.load_fubini :
    (∑ e : CliqueEdge G, kappa G e)
      = ∑ v : G.ι, (((G.N v).card.choose 2 : ℝ) / (((G.N v).card : ℝ) - 1)) := by sorry
