-- Prove2me | Theorems.hex_d7.hex_1e.Thm_Besicovitch_RationalInterval_inv_contains
-- name    : Besicovitch.RationalInterval.inv_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:56.652146+00:00
-- url     : https://prove2.me/theorems/d71e9d04-28d4-5c50-a3d0-f661bc97bb8f
-- title:
--   Rational Interval: inv contains
-- statement:
--   The Rational Interval construction uses the inv contains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L138-L152
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L138-L152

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
open Besicovitch.RationalInterval

theorem Besicovitch.RationalInterval.inv_contains {I : RationalInterval} {x : ℝ} (hx : I.Contains x)
    (h : 0 < I.lower ∨ I.upper < 0) : (I.inv h).Contains x⁻¹ := by sorry
