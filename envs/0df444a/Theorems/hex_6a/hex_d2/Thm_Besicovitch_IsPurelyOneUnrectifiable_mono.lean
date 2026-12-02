-- Prove2me | Theorems.hex_6a.hex_d2.Thm_Besicovitch_IsPurelyOneUnrectifiable_mono
-- name    : Besicovitch.IsPurelyOneUnrectifiable.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:59.004576+00:00
-- url     : https://prove2.me/theorems/6ad237e3-2fb4-5282-af7a-03ef7742504d
-- title:
--   Is Purely One Unrectifiable: mono
-- statement:
--   Pure one-unrectifiability is inherited by subsets.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L91-L94
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean#L91-L94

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

theorem Besicovitch.IsPurelyOneUnrectifiable.mono {s t : Set X} (hs : IsPurelyOneUnrectifiable s)
    (ht : t ⊆ s) : IsPurelyOneUnrectifiable t := by sorry
