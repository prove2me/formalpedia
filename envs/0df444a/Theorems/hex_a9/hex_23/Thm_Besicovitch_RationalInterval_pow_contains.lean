-- Prove2me | Theorems.hex_a9.hex_23.Thm_Besicovitch_RationalInterval_pow_contains
-- name    : Besicovitch.RationalInterval.pow_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:47.944102+00:00
-- url     : https://prove2.me/theorems/a9239540-2017-52a1-b98f-02ef86f005bc
-- title:
--   Rational Interval: pow contains
-- statement:
--   Interval powers contain the corresponding real powers.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L132-L136
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L132-L136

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

theorem Besicovitch.RationalInterval.pow_contains {I : RationalInterval} {x : ℝ} (hx : I.Contains x) :
    ∀ n, (I.pow n).Contains (x ^ n)
  := by sorry
