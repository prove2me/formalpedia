-- Prove2me | Theorems.hex_c9.hex_5f.Thm_Kyprianou_Ch10_Bridges_levy_density_right_limit
-- name    : Kyprianou.Ch10.Bridges.levy_density_right_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:33:36.468354+00:00
-- url     : https://prove2.me/theorems/c95f0f8b-cab8-5ac8-923d-0a42bc76644e
-- title:
--   The Lévy conditioning density is right continuous along stopping-time approximations
-- statement:
--   Before the killing time, a convergent sequence from the right is eventually alive and the path is right continuous. At or after killing, both densities vanish.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.levy_density_right_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (x t : Time) (w : Ω)
    (a : ℕ → Time) (ha : Tendsto a atTop (nhds t)) (hge : ∀ n, t ≤ a n) :
    Tendsto (fun n : ℕ => levyDensity X x (a n) w)
      atTop (nhds (levyDensity X x t w)) := by sorry
