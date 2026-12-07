-- Prove2me | Theorems.hex_82.hex_16.Thm_Kyprianou_Ch10_Bridges_forward_lamperti_initial_population
-- name    : Kyprianou.Ch10.Bridges.forward_lamperti_initial_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:15:02.501243+00:00
-- url     : https://prove2.me/theorems/8216e54d-2c59-5d3a-b49d-54d9c01cd735
-- title:
--   The forward Lamperti clock starts at the positive original height
-- statement:
--   The reciprocal integrand is strictly positive, so the inverse time at zero is zero. Right continuity prevents instantaneous negative passage, and a strictly positive killing time leaves the initial height alive.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.forward_lamperti_initial_population {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (ζ : Ω → Mass) (w : Ω) (hζ : 0 < ζ w) (h0 : 0 < X.path 0 w)
    (hm : Measurable (fun t => X.path t w))
    (hr : Tendsto (fun t => X.path t w) (nhdsWithin 0 (Ici 0)) (nhds (X.path 0 w))) :
    lampertiForward X ζ w 0 = ENNReal.ofReal (X.path 0 w) := by sorry
