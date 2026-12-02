-- Prove2me | Theorems.hex_6a.hex_93.Thm_Besicovitch_RationalExpression_enclosure_sound
-- name    : Besicovitch.RationalExpression.enclosure_sound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:58.116665+00:00
-- url     : https://prove2.me/theorems/6a936b18-0dd0-573a-9626-b6f4b9cfd902
-- title:
--   Rational Expression: enclosure sound
-- statement:
--   Every successful result of `enclosure` contains the real value of the expression.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L197-L252
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L197-L252

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalExpression

theorem Besicovitch.RationalExpression.enclosure_sound {n : ℕ} {f : RationalExpression n}
    {X : Fin n → RationalInterval} {x : Fin n → ℝ}
    (hx : ∀ i, (X i).Contains (x i)) {I : RationalInterval} (hI : f.enclosure X = some I) :
    I.Contains (f.eval x) := by sorry
