-- Prove2me | Theorems.hex_51.hex_bc.Thm_SimpleGraph_chromaticNumber_mycielski
-- name    : SimpleGraph.chromaticNumber_mycielski
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T13:00:34.699776+00:00
-- url     : https://prove2.me/theorems/51bc967a-0456-5b3b-a5dd-538293e59903
-- title:
--   Simple Graph: chromatic Number mycielski
-- statement:
--   The Mycielski construction increases a finite chromatic number by one.
--
--   Source: https://github.com/AItoBit/erdos-627-palomar/blob/4a98648f631e1be44b8fcd61f3f7bb48e7388e99/Erdos627/Mycielski.lean#L119-L124
-- source:
--   https://github.com/AItoBit/erdos-627-palomar/blob/4a98648f631e1be44b8fcd61f3f7bb48e7388e99/Erdos627/Mycielski.lean#L119-L124

module
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finite.Sum
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.SplitIfs
public import Definitions.hex_33.hex_f3.Def_Erdos627_Mycielski
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph
variable {V : Type*}
variable {G : SimpleGraph V} {α : Type*} {k : ℕ}

theorem SimpleGraph.chromaticNumber_mycielski (h : G.chromaticNumber = (k : ℕ∞)) :
    G.mycielski.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by sorry
