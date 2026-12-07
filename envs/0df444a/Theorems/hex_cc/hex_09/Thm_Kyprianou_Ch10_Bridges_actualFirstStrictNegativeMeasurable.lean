-- Prove2me | Theorems.hex_cc.hex_09.Thm_Kyprianou_Ch10_Bridges_actualFirstStrictNegativeMeasurable
-- name    : Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:17:15.852555+00:00
-- url     : https://prove2.me/theorems/cc09a73a-aba2-5ce4-9e81-9948cee020a3
-- title:
--   Measurability of first strict negative passage on the original driver
-- statement:
--   Use right continuity to replace existence of a strictly negative value before a given time by a test at some rational time; the passage-time sublevel set is a countable union of measurable coordinate events.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.actualFirstStrictNegativeMeasurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) :
    Measurable (Levy.firstStrictNegative X.path) := by sorry
