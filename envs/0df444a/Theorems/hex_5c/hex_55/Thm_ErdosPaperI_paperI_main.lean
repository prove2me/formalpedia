-- Prove2me | Theorems.hex_5c.hex_55.Thm_ErdosPaperI_paperI_main
-- name    : ErdosPaperI.paperI_main
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:03:39.660049+00:00
-- url     : https://prove2.me/theorems/5c553b32-069a-504b-bf72-23b8e3b6b8f7
-- title:
--   Erdos Paper I: paper I main
-- statement:
--   **Paper I, Theorem 1.1 (first edition).** For every split graph `G`,
--   `|E(G)| − 2 ν₃*(G) ≤ n²/6 + n`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L156-L158
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L156-L158

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_ac.hex_0e.Thm_PaperI_paperI_main

set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι

theorem ErdosPaperI.paperI_main (G : Split) : G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) := by sorry
