-- Prove2me | Theorems.hex_da.hex_f6.Thm_PaperI_Split_n_eq
-- name    : PaperI.Split.n_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:25.866536+00:00
-- url     : https://prove2.me/theorems/daf63421-12b2-4ed2-9b84-6e0c7daf6633
-- title:
--   Split: n eq
-- statement:
--   `n = p + |ι|` (definitional).
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L358-L358
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L358-L358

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

theorem PaperI.Split.n_eq : G.n = G.p + Fintype.card G.ι := by sorry
