-- Prove2me | Theorems.hex_c4.hex_04.Thm_Finset_card_mulStab_mul_card_image_coe
-- name    : Finset.card_mulStab_mul_card_image_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T00:56:51.396377+00:00
-- url     : https://prove2.me/theorems/c40476b1-209d-5612-b910-cff4b375680d
-- title:
--   Finset: card mul Stab mul card image coe
-- statement:
--   A version of Lagrange's theorem.
--
--   Source: https://github.com/veljjanoski/erdos338-palomar/blob/a699263d0f7cdce0e5b3026bce86eab30973d0f8/Erdos338/Kneser/MulStab.lean#L331-L365
-- source:
--   https://github.com/veljjanoski/erdos338-palomar/blob/a699263d0f7cdce0e5b3026bce86eab30973d0f8/Erdos338/Kneser/MulStab.lean#L331-L365

module
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Definitions.hex_2c.hex_c9.Def_Erdos338_Kneser_MulStab
set_option autoImplicit true
@[expose] public section
public section
open Function MulAction
open scoped Pointwise
open Finset
variable {ι α : Type*}
local notation s " +ₛ " N => Finset.image ((↑) : α → α ⧸ N) s
local notation s " +ˢ " N => Set.image ((↑) : α → α ⧸ N) s
variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}

theorem Finset.card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #((s +ₛ stabilizer α (↑(s * t) : Set α)) * (t +ₛ stabilizer α (↑(s * t) : Set α))) =
        #(s * t) := by sorry
