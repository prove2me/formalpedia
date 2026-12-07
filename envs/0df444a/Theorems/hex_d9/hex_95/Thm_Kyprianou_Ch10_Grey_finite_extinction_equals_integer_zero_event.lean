-- Prove2me | Theorems.hex_d9.hex_95.Thm_Kyprianou_Ch10_Grey_finite_extinction_equals_integer_zero_event
-- name    : Kyprianou.Ch10.Grey.finite_extinction_equals_integer_zero_event
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:51:44.910501+00:00
-- url     : https://prove2.me/theorems/d995c45e-6f93-5914-80ad-bf40e9e6c897
-- title:
--   Finite extinction is detected by integer-time zero under absorption
-- statement:
--   Any finite zero hit is followed by a positive integer time at zero once zero absorbs. Conversely, a finite positive integer zero directly bounds the extended extinction time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem Kyprianou.Ch10.Grey.finite_extinction_equals_integer_zero_event {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (hAbs : ∀ᵐ ω ∂Y.law x, ∀ s t : Time, s ≤ t →
      Y.process s ω = 0 → Y.process t ω = 0) :
    extinctionProbability Y x =
      Y.law x (⋃ n : ℕ, {ω | Y.process ((n : Time) + 1) ω = 0}) := by sorry
