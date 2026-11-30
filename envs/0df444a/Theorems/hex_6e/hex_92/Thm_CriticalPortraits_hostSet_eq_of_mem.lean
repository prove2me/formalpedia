-- Prove2me | Theorems.hex_6e.hex_92.Thm_CriticalPortraits_hostSet_eq_of_mem
-- name    : CriticalPortraits.hostSet_eq_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:26:58.276576+00:00
-- url     : https://prove2.me/theorems/6e92c666-c996-45ed-81dc-a4dd4a8e8a9b
-- title:
--   Critical Portraits: host Set eq of mem
-- statement:
--   `hostSet P u` is THE block containing the survivor `u`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Injectivity.lean#L835-L839
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Injectivity.lean#L835-L839

module
public import Definitions.hex_a8.hex_b5.Def_LeanPool_CriticalPortraits_Forward
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_a4.hex_7e.Def_LeanPool_CriticalPortraits_Injectivity
set_option autoImplicit true
@[expose] public section
public section
open Finset
open scoped BigOperators
open CriticalPortraits
open Finset
open scoped BigOperators
variable {d m : ℕ}

theorem CriticalPortraits.hostSet_eq_of_mem {P : Finset (Finset (ZMod (d * m)))} (hP : Portrait d m P)
    {u : ZMod (d * m)} (hu : u ∈ T P) {S : Finset (ZMod (d * m))} (hSP : S ∈ P) (huS : u ∈ S) :
    hostSet P u hu = S := by sorry
