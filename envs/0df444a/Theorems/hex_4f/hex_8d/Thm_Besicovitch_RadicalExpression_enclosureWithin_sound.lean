-- Prove2me | Theorems.hex_4f.hex_8d.Thm_Besicovitch_RadicalExpression_enclosureWithin_sound
-- name    : Besicovitch.RadicalExpression.enclosureWithin_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:54.127789+00:00
-- url     : https://prove2.me/theorems/4f8df877-bf63-5805-a5dd-48524b7ffccd
-- title:
--   Radical Expression: enclosure Within sound
-- statement:
--   A successful widened enclosure contains the real value of the expression.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean#L172-L190
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RadicalInterval.lean#L172-L190

module
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
public import Mathlib.Analysis.Real.Sqrt
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RadicalExpression

theorem Besicovitch.RadicalExpression.enclosureWithin_sound {n : ℕ} {f : RadicalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ} (hx : ∀ i, (X i).Contains (x i))
    {target : RationalInterval} (h : f.enclosureWithin X target = some target) :
    target.Contains (f.eval x) := by sorry
