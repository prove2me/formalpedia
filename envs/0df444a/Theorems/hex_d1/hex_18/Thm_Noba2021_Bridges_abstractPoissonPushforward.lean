-- Prove2me | Theorems.hex_d1.hex_18.Thm_Noba2021_Bridges_abstractPoissonPushforward
-- name    : Noba2021.Bridges.abstractPoissonPushforward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:49.915091+00:00
-- url     : https://prove2.me/theorems/d118ca86-162b-5ee5-b68b-d4fff6eea583
-- title:
--   Measurable pushforward of an abstract Poisson random measure
-- statement:
--   Push a Poisson random measure and its intensity through any measurable map; all count and independence properties transfer via measurable preimages.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.abstractPoissonPushforward {Ω E Z : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace Z] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Measure E) (N : Ω → Measure E)
    (hN : Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P m N)
    (f : E → Z) (hf : Measurable f) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
      (m.map f) (fun ω => (N ω).map f) := by sorry
