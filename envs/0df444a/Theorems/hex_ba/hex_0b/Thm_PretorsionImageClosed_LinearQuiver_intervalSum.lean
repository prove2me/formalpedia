-- Prove2me | Theorems.hex_ba.hex_0b.Thm_PretorsionImageClosed_LinearQuiver_intervalSum
-- name    : PretorsionImageClosed.LinearQuiver.intervalSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:23:39.619674+00:00
-- url     : https://prove2.me/theorems/ba0b7a71-8883-47c6-83a4-cfb01e28d7f9
-- title:
--   Linear Quiver: interval Sum
-- statement:
--   **Structure theorem.** Every representation of the linearly oriented quiver
--   is an iterated direct sum of interval representations.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/LinearQuiver/Decomposition.lean#L264-L283
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/LinearQuiver/Decomposition.lean#L264-L283

module
public import Definitions.hex_37.hex_4a.Def_PretorsionImageClosed_Biproducts_Basic
public import Definitions.hex_ac.hex_21.Def_PretorsionImageClosed_LinearQuiver_Hom
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Definitions.hex_2b.hex_9e.Def_PretorsionImageClosed_LinearQuiver_Decomposition
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}

theorem PretorsionImageClosed.LinearQuiver.intervalSum (X : Statement.LinRep k n) : IntervalSum X := by sorry
