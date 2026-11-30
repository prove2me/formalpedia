-- Prove2me | Theorems.hex_c5.hex_0e.Thm_ErdosPaperI_fracPackingNumber_eq_lib
-- name    : ErdosPaperI.fracPackingNumber_eq_lib
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:50:44.345375+00:00
-- url     : https://prove2.me/theorems/c50eeda7-5719-5f78-bfb1-c5211b154abf
-- title:
--   Erdos Paper I: frac Packing Number eq lib
-- statement:
--   Transfer of `ν₃*` to the library.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L168-L169
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L168-L169

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι

theorem ErdosPaperI.fracPackingNumber_eq_lib {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : fracPackingNumber G = PaperI.fracPackingNumber G := by sorry
