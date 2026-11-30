-- Prove2me | Theorems.hex_78.hex_e6.Thm_ErdosPaperI_split_main
-- name    : ErdosPaperI.split_main
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:06:38.809589+00:00
-- url     : https://prove2.me/theorems/78e64350-3dfe-4145-93dd-b89284daba86
-- title:
--   Erdos Paper I: split main
-- statement:
--   **Paper I, Theorem 1.1 (sharp form), on `SimpleGraph`.** For every split graph `G` on `n`
--   vertices, `|E(G)| − 2 ν₃*(G) ≤ n²/6 + n/2`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L173-L178
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L173-L178

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_83.hex_1e.Thm_PaperI_split_main

set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι

theorem ErdosPaperI.split_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsSplit G) :
    (G.edgeFinset.card : ℝ) - 2 * fracPackingNumber G ≤
      (Fintype.card V : ℝ) ^ 2 / 6 + (Fintype.card V : ℝ) / 2 := by sorry
