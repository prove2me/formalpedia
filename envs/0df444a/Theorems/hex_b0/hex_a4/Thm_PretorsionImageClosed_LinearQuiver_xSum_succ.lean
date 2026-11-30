-- Prove2me | Theorems.hex_b0.hex_a4.Thm_PretorsionImageClosed_LinearQuiver_xSum_succ
-- name    : PretorsionImageClosed.LinearQuiver.xSum_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T04:22:35.028968+00:00
-- url     : https://prove2.me/theorems/b0a4703b-f9c9-5ce9-840f-1bcf8ab9e859
-- title:
--   Linear Quiver: x Sum succ
-- statement:
--   Equation (8.8): the weighted count for `n + 1` vertices is `Q_n(1 + qx, q)`.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/LinearQuiver/FamilyRestriction.lean#L445-L457
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/LinearQuiver/FamilyRestriction.lean#L445-L457

module
public import Definitions.hex_d1.hex_8e.Def_PretorsionImageClosed_LinearQuiver_IntervalFamilies
public import Definitions.hex_89.hex_9c.Def_PretorsionImageClosed_Gandhi_ColumnSum
public import Definitions.hex_e2.hex_e7.Def_PretorsionImageClosed_LinearQuiver_FamilyRestriction
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open Statement Polynomial Finset
open PretorsionImageClosed.LinearQuiver
variable {n : ℕ}

theorem PretorsionImageClosed.LinearQuiver.xSum_succ (n : ℕ) : xSum (n + 1) = (fSum n).comp U := by sorry
