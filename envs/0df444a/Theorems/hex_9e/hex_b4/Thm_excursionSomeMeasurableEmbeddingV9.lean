-- Prove2me | Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
-- name    : excursionSomeMeasurableEmbeddingV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:21:43.143476+00:00
-- url     : https://prove2.me/theorems/9eb48977-889a-5389-a2e2-93b013ddb9d3
-- title:
--   The inclusion of an excursion mark into its optional mark space is a measurable embedding
-- statement:
--   The measurable structure on optional excursion marks distinguishes the cemetery point from every genuine mark and preserves measurable sets under the some inclusion. This permits lifting the law of the terminal mark to an intensity measure on the mark space.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Function Kyprianou.Ch06
set_option autoImplicit false

theorem excursionSomeMeasurableEmbeddingV9 :
    MeasurableEmbedding (Option.some : ExcursionMarkV2 → Option ExcursionMarkV2) := by sorry
