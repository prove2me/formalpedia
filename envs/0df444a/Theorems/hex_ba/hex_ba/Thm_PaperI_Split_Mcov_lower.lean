-- Prove2me | Theorems.hex_ba.hex_ba.Thm_PaperI_Split_Mcov_lower
-- name    : PaperI.Split.Mcov_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:13.254076+00:00
-- url     : https://prove2.me/theorems/baba990a-d965-43c6-b5aa-6fd4bd57bd8c
-- title:
--   Split: Mcov lower
-- statement:
--   **(L55) Uniform lower bound.** `M(κ) ≥ R(p,q) − p/2`. Assembles §5–7 from the sub-tree.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L971-L1001
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L971-L1001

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

theorem PaperI.Split.Mcov_lower :
    ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2 ≤ G.Mcov := by sorry
