-- Prove2me | Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
-- name    : stoppedExcursionNormalizedAdjacentProductLawV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:25:09.70427+00:00
-- url     : https://prove2.me/theorems/9cce7bcf-646f-55e0-9593-8dcd4f6d5cc3
-- title:
--   Normalized adjacent excursion windows have a product law
-- statement:
--   Condition on survival through two adjacent local-time windows. The configuration on each window, with the second window shifted to the origin, has the corresponding conditional single-window law, and the two configurations are independent.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Theorems.hex_1a.hex_22.Thm_stoppedExcursionAdjacentWindowFactorisationV8
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stoppedExcursionNormalizedAdjacentProductLawV9
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config) (s u : NNReal) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
    let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    Measure.map (fun w => (pre s w,next w)) (Q (s+u)) =
      (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u)) := by sorry
