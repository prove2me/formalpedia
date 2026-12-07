-- Prove2me | Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value
-- name    : Kyprianou.Ch10.Grey.supercritical_iff_negative_mechanism_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:02:20.134347+00:00
-- url     : https://prove2.me/theorems/5f5e24d6-1885-546c-a1fe-e1c7d904cc55
-- title:
--   The branching mechanism has negative right slope exactly when it is negative somewhere
-- statement:
--   Convexity makes the zero-based secant nondecreasing and gives an extended right limit. Its infimum is negative exactly when a secant is negative.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.supercritical_iff_negative_mechanism_value (T : Mechanism.Parameters) (hk : T.killing = 0) :
    SupercriticalMechanism (Mechanism.psi T) ↔
      ∃ θ : Time, 0 < θ ∧ Mechanism.psi T θ < 0 := by sorry
