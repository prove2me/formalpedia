-- Prove2me | Theorems.hex_4c.hex_0c.Thm_Kyprianou_Ch10_Bridges_critical_conditioned_initial_mass
-- name    : Kyprianou.Ch10.Bridges.critical_conditioned_initial_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T20:31:00.714436+00:00
-- url     : https://prove2.me/theorems/4c0cb9ba-055e-58bd-9b3b-050783a84017
-- title:
--   The critical conditioned population retains its initial mass
-- statement:
--   The event of a wrong initial mass is visible at time one. It is null under the original law, so its finite-history density integral is zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.critical_conditioned_initial_mass
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (C : Conditioning.CandidateLaw Ω) (hC : IsPopulationConditioning Y 0 x C) :
    ∀ᵐ w ∂C.tilted, Y.process 0 w = (x : Mass) := by sorry
