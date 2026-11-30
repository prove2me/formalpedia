-- Prove2me | Theorems.hex_c9.hex_2d.Thm_BrooksTheorem_Aux_sq_ne
-- name    : BrooksTheorem.Aux.sq_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T02:27:49.77762+00:00
-- url     : https://prove2.me/theorems/c92d36c3-44f2-430c-9141-c200c5ee63d0
-- title:
--   Aux: sq ne
-- statement:
--   The Aux construction uses the sq ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/BrooksLib/Cycle.lean#L65-L66
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/BrooksLib/Cycle.lean#L65-L66

module
public import Definitions.hex_21.hex_45.Def_BrooksLib_Greedy
public import Definitions.hex_13.hex_fd.Def_BrooksLib_Cycle
set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open BrooksTheorem
open BrooksTheorem.Aux
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) (h2 : ∀ v, (nb G v).card = 2) (v0 v1 : V) (h01 : G.Adj v0 v1)
include h2

theorem BrooksTheorem.Aux.sq_ne (n : ℕ) : sq G v0 v1 (n + 2) ≠ sq G v0 v1 n := by sorry
