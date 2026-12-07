-- Prove2me | Theorems.hex_9c.hex_c1.Thm_Kyprianou_Ch10_Grey_critical_conditioned_low_observation_bound
-- name    : Kyprianou.Ch10.Grey.critical_conditioned_low_observation_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:50:29.303176+00:00
-- url     : https://prove2.me/theorems/9cc188f6-8207-5c7a-9d9d-bff5b738c555
-- title:
--   Critical conditioned low observations are bounded by original survival
-- statement:
--   At the first low observation the critical density is at most the mass threshold divided by initial mass, and its density vanishes if the original path had already reached zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem Kyprianou.Ch10.Grey.critical_conditioned_low_observation_bound {Ω ι : Type} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hT : HasIdentifiedMechanism Y T)
    (x b r : Time) (hr : 0 < r) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsPopulationConditioning Y 0 x C)
    (s : ι → Time) (hs : Monotone s) (hR : ∀ i, r ≤ s i) :
    C.tilted (⋃ i, {w | Y.process (s i) w ≤ (b : Mass)}) ≤
      ((b : Mass) / (x : Mass)) * Y.law x {w | Y.process r w ≠ 0} := by sorry
