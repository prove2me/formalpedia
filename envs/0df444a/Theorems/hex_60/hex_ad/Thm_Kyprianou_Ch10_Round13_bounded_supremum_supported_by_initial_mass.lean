-- Prove2me | Theorems.hex_60.hex_ad.Thm_Kyprianou_Ch10_Round13_bounded_supremum_supported_by_initial_mass
-- name    : Kyprianou.Ch10.Round13.bounded_supremum_supported_by_initial_mass
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:48:52.931256+00:00
-- url     : https://prove2.me/theorems/60ad583d-2e6c-532c-a6fe-03ee356a1703
-- title:
--   The bounded-supremum event of Corollary 10.8 is carried by the initial mass
-- statement:
--   The whole-path supremum dominates the initial population, so the bounded-supremum event of Corollary 10.8 is carried by the initial mass: a path that starts at x cannot have its supremum below x, and the bounded-supremum event is dominated by the initial-mass sublevel event. The hypothesis x at most a of the corollary is therefore forced by the model rather than imposed by the formulation.
-- source:
--   Kyprianou (2006), Chapter 10; campaign round thirteen audit of the three repair obligations

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup)

theorem Kyprianou.Ch10.Round13.bounded_supremum_supported_by_initial_mass :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (x a : Kyprianou.Ch10.Time), a < x →
      ((∀ ω : Ω, Y.process 0 ω = (x : Kyprianou.Ch10.Mass) →
          ¬ (Kyprianou.Ch10.StageD.populationSup Y ω ≤ (a : Kyprianou.Ch10.Mass))) ∧
       (Y.law x) {ω | Kyprianou.Ch10.StageD.populationSup Y ω ≤ (a : Kyprianou.Ch10.Mass)}
          ≤ (Y.law x) {ω | Y.process 0 ω ≤ (a : Kyprianou.Ch10.Mass)}):= by
  sorry
