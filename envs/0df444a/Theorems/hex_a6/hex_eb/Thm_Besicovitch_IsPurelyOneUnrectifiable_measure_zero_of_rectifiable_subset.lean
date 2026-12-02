-- Prove2me | Theorems.hex_a6.hex_eb.Thm_Besicovitch_IsPurelyOneUnrectifiable_measure_zero_of_rectifiable_subset
-- name    : Besicovitch.IsPurelyOneUnrectifiable.measure_zero_of_rectifiable_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:24.855886+00:00
-- url     : https://prove2.me/theorems/a6ebcdff-3fc4-54a6-8ad6-b86e1f0a685e
-- title:
--   Is Purely One Unrectifiable: measure zero of rectifiable subset
-- statement:
--   A rectifiable subset of a purely unrectifiable set has zero Hausdorff one-measure.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L97-L100
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L97-L100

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

theorem Besicovitch.IsPurelyOneUnrectifiable.measure_zero_of_rectifiable_subset {s t : Set X}
    (hs : IsPurelyOneUnrectifiable s) (ht : IsCountablyOneRectifiable t) (hts : t ⊆ s) :
    μH[1] t = 0 := by sorry
