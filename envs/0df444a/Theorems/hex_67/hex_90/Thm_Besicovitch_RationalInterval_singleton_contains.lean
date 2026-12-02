-- Prove2me | Theorems.hex_67.hex_90.Thm_Besicovitch_RationalInterval_singleton_contains
-- name    : Besicovitch.RationalInterval.singleton_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:41.590191+00:00
-- url     : https://prove2.me/theorems/679012e7-ca7a-520d-9a03-a6dfeb25f672
-- title:
--   Rational Interval: singleton contains
-- statement:
--   The Rational Interval construction uses the singleton contains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L76-L77
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L76-L77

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

theorem Besicovitch.RationalInterval.singleton_contains (q : ℚ) : (singleton q).Contains q := by sorry
