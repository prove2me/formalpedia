-- Prove2me | Theorems.hex_89.hex_8c.Thm_Besicovitch_isCountablyOneRectifiable_iUnion
-- name    : Besicovitch.isCountablyOneRectifiable_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:43.50946+00:00
-- url     : https://prove2.me/theorems/898c40c5-f13b-531a-a683-f028c2a02f17
-- title:
--   Besicovitch: is Countably One Rectifiable i Union
-- statement:
--   A countable union of countably one-rectifiable sets is countably one-rectifiable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L55-L70
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L55-L70

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Data.Nat.Pairing
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory NNReal
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem Besicovitch.isCountablyOneRectifiable_iUnion {s : ℕ → Set X}
    (hs : ∀ i, IsCountablyOneRectifiable (s i)) :
    IsCountablyOneRectifiable (⋃ i, s i) := by sorry
