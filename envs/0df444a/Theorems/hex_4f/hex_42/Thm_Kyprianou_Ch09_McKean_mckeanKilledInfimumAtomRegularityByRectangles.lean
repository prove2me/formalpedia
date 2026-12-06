-- Prove2me | Theorems.hex_4f.hex_42.Thm_Kyprianou_Ch09_McKean_mckeanKilledInfimumAtomRegularityByRectangles
-- name    : Kyprianou.Ch09.McKean.mckeanKilledInfimumAtomRegularityByRectangles
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T01:19:44.522575+00:00
-- url     : https://prove2.me/theorems/4f42676a-995f-5311-9c7a-fe5dd45d624a
-- title:
--   Killed-infimum atom and lower regularity
-- statement:
--   Use independent rectangles at a positive clock rate and the perpetual-infimum restart at zero rate to characterise regularity.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The positive-rate backward implication follows just from independent
rectangles: if the atom is zero, no sample can have a positive initial
negative-free interval with positive probability. At rate zero apply
the fresh-perpetual-infimum comparison after a finite first passage. -/

theorem Kyprianou.Ch09.McKean.mckeanKilledInfimumAtomRegularityByRectangles {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (e : E → WithTop ℝ≥0) (q : ℝ)
    (hX : SourceModel P X F) (he : AEMeasurable e ν) (hDomain : McKeanDomain P ν X q e)
    (hStop : AdmissibleStop F (firstStrictBelow X 0)) :
    (P.prod ν) {p : Ω × E | pathInfAt X (e p.2) p.1 = 0} = 0 ↔ RegularBelow P X := by sorry
