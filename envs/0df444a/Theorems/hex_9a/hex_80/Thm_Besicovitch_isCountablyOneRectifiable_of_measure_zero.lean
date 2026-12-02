-- Prove2me | Theorems.hex_9a.hex_80.Thm_Besicovitch_isCountablyOneRectifiable_of_measure_zero
-- name    : Besicovitch.isCountablyOneRectifiable_of_measure_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:47.330568+00:00
-- url     : https://prove2.me/theorems/9a80314a-3bc0-50cf-8608-37cdb710d712
-- title:
--   Besicovitch: is Countably One Rectifiable of measure zero
-- statement:
--   A set of zero Hausdorff one-measure is countably one-rectifiable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L41-L46
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L41-L46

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

theorem Besicovitch.isCountablyOneRectifiable_of_measure_zero [Nonempty X] {s : Set X}
    (hs : μH[1] s = 0) : IsCountablyOneRectifiable s := by sorry
