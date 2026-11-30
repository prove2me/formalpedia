-- Prove2me | Theorems.hex_ac.hex_0e.Thm_PaperI_paperI_main
-- name    : PaperI.paperI_main
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:44:12.046957+00:00
-- url     : https://prove2.me/theorems/ac0e432e-bb01-5a38-a4e0-0bb80320b186
-- title:
--   Paper I: paper I main
-- statement:
--   **Paper I, Theorem 1.1.** For every split graph `G`, `|E| − 2 ν₃* ≤ n²/6 + n`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1303-L1331
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Statement.lean#L1303-L1331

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

theorem PaperI.paperI_main (G : Split) :
    G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) := by sorry
