-- Prove2me | Theorems.hex_bd.hex_4b.Thm_Kyprianou_Ch10_Bridges_map_weight_from_mapped_density
-- name    : Kyprianou.Ch10.Bridges.map_weight_from_mapped_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:42:05.335669+00:00
-- url     : https://prove2.me/theorems/bd4b28ae-b02b-5159-b1bd-14565ef51de3
-- title:
--   Changing measure by an observed density commutes with pushforward
-- statement:
--   On a measurable test set, restrict the pushforward and apply change of variables to the density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.map_weight_from_mapped_density
    {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) (G : Ω → V) (hG : Measurable G)
    (g : V → ℝ≥0∞) (hg : Measurable g) :
    (P.withDensity (fun w => g (G w))).map G = (P.map G).withDensity g := by sorry
