-- Prove2me | Theorems.hex_ae.hex_1b.Thm_PaperI_Split_residual_of_not_mem_Hi
-- name    : PaperI.Split.residual_of_not_mem_Hi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:12.392357+00:00
-- url     : https://prove2.me/theorems/ae1bd7ed-c20c-4165-85a4-c1ceca9719ce
-- title:
--   Split: residual of not mem Hi
-- statement:
--   Off `H` the residual capacity is exactly `1-κ_e` (since `κ_e < 1`).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1023-L1029
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1023-L1029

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

theorem PaperI.Split.residual_of_not_mem_Hi (e : CliqueEdge G) (he : e ∉ Hi G) :
    residual G e = 1 - kappa G e := by sorry
