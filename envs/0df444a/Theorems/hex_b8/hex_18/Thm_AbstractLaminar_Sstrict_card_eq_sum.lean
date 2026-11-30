-- Prove2me | Theorems.hex_b8.hex_18.Thm_AbstractLaminar_Sstrict_card_eq_sum
-- name    : AbstractLaminar.Sstrict_card_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:26:16.879953+00:00
-- url     : https://prove2.me/theorems/b818917d-3662-42a3-bcce-ebaa52c60ddb
-- title:
--   Abstract Laminar: Sstrict card eq sum
-- statement:
--   Strict edges decompose as the sum of root subtrees.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Forward.lean#L283-L291
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Forward.lean#L283-L291

module
public import Definitions.hex_1c.hex_d7.Def_LeanPool_CriticalPortraits_Core
public import Definitions.hex_dc.hex_a9.Def_LeanPool_CriticalPortraits_Portraits
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_a8.hex_b5.Def_LeanPool_CriticalPortraits_Forward
set_option autoImplicit true
@[expose] public section
public section
open AbstractLaminar
open Finset
variable {ι : Type*} [DecidableEq ι]
variable (fam : Family ι)
variable {a b : ℕ}

theorem AbstractLaminar.Sstrict_card_eq_sum :
    (Sstrict fam a b).card = ∑ r ∈ Roots fam a b, N fam (fam.lo r) (fam.hi r) := by sorry
