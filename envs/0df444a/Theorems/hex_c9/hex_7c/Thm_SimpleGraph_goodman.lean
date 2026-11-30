-- Prove2me | Theorems.hex_c9.hex_7c.Thm_SimpleGraph_goodman
-- name    : SimpleGraph.goodman
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T08:41:42.023737+00:00
-- url     : https://prove2.me/theorems/c97cabad-eb24-4df8-a986-760eca909007
-- title:
--   Simple Graph: goodman
-- statement:
--   **Goodman's formula.** For a red/blue colouring of `K_n` given by `G` and `Gᶜ`, twice the
--   number of monochromatic triangles plus the number of mixed wedges is `2 * C(n, 3)`.
--
--   Source: https://github.com/Egly443/lean-goodman-supersaturation/blob/6c32aa44315c4627ceff231bd15c8d48fa4bf2e7/GoodmanSupersaturation/Goodman.lean#L385-L388
-- source:
--   https://github.com/Egly443/lean-goodman-supersaturation/blob/6c32aa44315c4627ceff231bd15c8d48fa4bf2e7/GoodmanSupersaturation/Goodman.lean#L385-L388

module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Definitions.hex_bb.hex_da.Def_GoodmanSupersaturation_Goodman
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SimpleGraph
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [Fintype V]

theorem SimpleGraph.goodman :
    2 * (#(G.cliqueFinset 3) + #(Gᶜ.cliqueFinset 3)) + ∑ v, G.degree v * Gᶜ.degree v =
      2 * (Fintype.card V).choose 3 := by sorry
