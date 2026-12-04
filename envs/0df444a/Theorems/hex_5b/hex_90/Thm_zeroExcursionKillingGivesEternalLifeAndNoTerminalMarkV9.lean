-- Prove2me | Theorems.hex_5b.hex_90.Thm_zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
-- name    : zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:45:06.560724+00:00
-- url     : https://prove2.me/theorems/5b90a6b4-bf0a-55e1-9b31-4fda36a05336
-- title:
--   A zero excursion killing rate gives eternal life and no terminal mark
-- statement:
--   If every finite local-time horizon is survived with probability one, then intersecting these events over the natural horizons places the lifetime at infinity almost surely. Thus at zero killing rate there is no terminal mark.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem zeroExcursionKillingGivesEternalLifeAndNoTerminalMarkV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (hLife : Measurable life) (hs : SurvivalLaw P life 0)
    (ht : ∀ᵐ w ∂P, life w = ⊤ → term w = none) :
    ∀ᵐ w ∂P, life w = ⊤ ∧ term w = none := by sorry
