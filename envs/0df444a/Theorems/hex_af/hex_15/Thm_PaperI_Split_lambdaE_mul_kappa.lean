-- Prove2me | Theorems.hex_af.hex_15.Thm_PaperI_Split_lambdaE_mul_kappa
-- name    : PaperI.Split.lambdaE_mul_kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:36.994814+00:00
-- url     : https://prove2.me/theorems/af150b56-c329-414a-aeba-9cf86924760e
-- title:
--   Split: lambda E mul kappa
-- statement:
--   The defining property of `λ_e`: `λ_e · κ_e = min{κ_e, 1}` (using `κ_e ≥ 0`).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L222-L226
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L222-L226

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

theorem PaperI.Split.lambdaE_mul_kappa (e : CliqueEdge G) :
    lambdaE G e * kappa G e = min (kappa G e) 1 := by sorry
