-- Prove2me | Theorems.hex_b3.hex_72.Thm_Besicovitch_IsCountablyOneRectifiable_mono
-- name    : Besicovitch.IsCountablyOneRectifiable.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:56.98302+00:00
-- url     : https://prove2.me/theorems/b372addc-25cf-54c7-b517-bebcb80acf30
-- title:
--   Is Countably One Rectifiable: mono
-- statement:
--   A subset of a countably one-rectifiable set is countably one-rectifiable.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L33-L38
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L33-L38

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

theorem Besicovitch.IsCountablyOneRectifiable.mono {s t : Set X} (hs : IsCountablyOneRectifiable s)
    (ht : t ⊆ s) : IsCountablyOneRectifiable t := by sorry
