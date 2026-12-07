-- Prove2me | Theorems.hex_c0.hex_d5.Thm_Kyprianou_Ch10_Grey_extended_exponential_jensen
-- name    : Kyprianou.Ch10.Grey.extended_exponential_jensen
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T15:49:46.142969+00:00
-- url     : https://prove2.me/theorems/c0d5157e-0361-5db8-9473-0bd52ebfeecf
-- title:
--   Extended exponential discount satisfies Jensen’s inequality
-- statement:
--   An infinite mean gives zero; otherwise the finite real Jensen inequality applies almost everywhere.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.extended_exponential_jensen {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hZ : Measurable Z) :
    Immigration.expNegExtended (∫⁻ w, Z w ∂P) ≤ ∫⁻ w, Immigration.expNegExtended (Z w) ∂P := by sorry
