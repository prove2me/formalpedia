-- Prove2me | Theorems.hex_8d.hex_56.Thm_BrooksColouring_colorable_of_cliqueFree
-- name    : BrooksColouring.colorable_of_cliqueFree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:10:16.531127+00:00
-- url     : https://prove2.me/theorems/8d569152-a715-5ed4-847a-bac1623e12fe
-- title:
--   Brooks Colouring: colorable of clique Free
-- statement:
--   **Brooks' theorem, clique form.** For `k ≥ 3`, a finite graph of maximum degree at most `k`
--   without a `(k + 1)`-clique is `k`-colourable.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L36-L38
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean#L36-L38

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Definitions.hex_ba.hex_5b.Def_Brooks_Solution
public import Theorems.hex_6c.hex_18.Thm_BrooksTheorem_colorable_of_cliqueFree

set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
open BrooksColouring
variable {V : Type*}

theorem BrooksColouring.colorable_of_cliqueFree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : 3 ≤ k) (hΔ : G.maxDegree ≤ k) (hK : G.CliqueFree (k + 1)) : G.Colorable k := by sorry
