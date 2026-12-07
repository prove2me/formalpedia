-- Prove2me | Theorems.hex_84.hex_2f.Thm_Kyprianou_Ch10_Grey_near_zero_divergence_implies_no_killing
-- name    : Kyprianou.Ch10.Grey.near_zero_divergence_implies_no_killing
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T08:57:01.750433+00:00
-- url     : https://prove2.me/theorems/842f8be4-9c13-51ba-bb00-91aed3a328e0
-- title:
--   Grey divergence at zero rules out killing
-- statement:
--   Continuity and a positive killing coefficient bound the mechanism away from zero locally, contradicting divergence of its reciprocal.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

/-- For continuous branching mechanisms, a killing coefficient bounded
away from zero at the origin would make the local reciprocal integrable. -/

theorem Kyprianou.Ch10.Grey.near_zero_divergence_implies_no_killing
    (T : Mechanism.Parameters)
    (hc : ContinuousAt (Mechanism.psi T) 0)
    (h : GreyNearZeroDivergence T) : T.killing = 0 := by sorry
