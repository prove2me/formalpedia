-- Prove2me | Theorems.hex_72.hex_be.Thm_Kyprianou_Ch10_Grey_conservative_iff_grey_near_zero
-- name    : Kyprianou.Ch10.Grey.conservative_iff_grey_near_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:26:27.218315+00:00
-- url     : https://prove2.me/theorems/72be9177-a4f5-50f8-a7cb-366771355ea9
-- title:
--   The full Grey conservativeness equivalence
-- statement:
--   A nonzero killing coefficient rules out both properties. Without killing, convexity gives either a nonnegative mechanism or a genuine negative interval adjacent to zero. Use the certified Grey comparisons on the negative branch and the nonnegative-flow criterion and secant bound otherwise.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.conservative_iff_grey_near_zero {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hT : HasIdentifiedMechanism Y T) :
    ConservativePopulation Y ↔ GreyNearZeroDivergence T := by sorry
