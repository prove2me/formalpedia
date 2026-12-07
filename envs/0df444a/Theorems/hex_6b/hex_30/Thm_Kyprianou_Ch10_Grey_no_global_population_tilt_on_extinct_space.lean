-- Prove2me | Theorems.hex_6b.hex_30.Thm_Kyprianou_Ch10_Grey_no_global_population_tilt_on_extinct_space
-- name    : Kyprianou.Ch10.Grey.no_global_population_tilt_on_extinct_space
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:34:40.1488+00:00
-- url     : https://prove2.me/theorems/6b30439e-d467-5e60-9ca7-2524ffdb8fa7
-- title:
--   Finite-time size-biased laws need not extend on the original sample space
-- statement:
--   Each integer-time zero event has zero tilted mass by its own finite-history density. If all sample paths eventually vanish at an integer, the union is the entire space, contradicting unit mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem Kyprianou.Ch10.Grey.no_global_population_tilt_on_extinct_space {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (ρ : ℝ) (x : Time)
    (hPath : ∀ w : Ω, ∃ n : ℕ, Y.process ((n : Time) + 1) w = 0) :
    ¬ (∃ C : Conditioning.CandidateLaw Ω,
      IsPopulationConditioning Y ρ x C ∧ C.tilted univ = 1) := by sorry
