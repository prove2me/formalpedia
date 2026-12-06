-- Prove2me | Theorems.hex_71.hex_df.Thm_Kyprianou_Ch09_AppellLane_actualExpMaximumAEMeasurable
-- name    : Kyprianou.Ch09.AppellLane.actualExpMaximumAEMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:02:07.028055+00:00
-- url     : https://prove2.me/theorems/71dfbb72-7a9b-59b7-9059-2a1e783eabe6
-- title:
--   Measurability of the actual exponentially observed supremum
-- statement:
--   Let $X$ be an actual Chapter 9 source process and let the independent observation time $e$ on the second probability space be almost everywhere measurable and almost surely finite. A measurable finite running-supremum observer on the raw path space gives an almost everywhere measurable representative of the actual supremum of $X$ up to $e$ on the product probability space. The claim uses the bounded finite prefixes and right continuity on the common càdlàg event.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.9 (supporting lemma).

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.AppellLane.actualExpMaximumAEMeasurable {Ω E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (e : E → WithTop ℝ≥0) (he : AEMeasurable e ν)
    (hefin : ν {η | e η = ⊤} = 0)
    (G : (ℝ≥0 → ℝ) × WithTop ℝ≥0 → ℝ) (hG : Measurable G)
    (hGgeom : ∀ f : ℝ≥0 → ℝ, f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t : ℝ≥0, BddAbove (f '' Iic t)) →
      ∀ t : ℝ≥0, G (f,(t : WithTop ℝ≥0)) = sSup (f '' Iic t)) :
    AEMeasurable (Kyprianou.Ch09.B1.expMaximum X e) (P.prod ν) := by sorry
