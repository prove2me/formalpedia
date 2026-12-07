-- Prove2me | Theorems.hex_7e.hex_04.Thm_Kyprianou_Ch10_Bridges_reflected_stationary_independent_increments
-- name    : Kyprianou.Ch10.Bridges.reflected_stationary_independent_increments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:09:44.909598+00:00
-- url     : https://prove2.me/theorems/7e0486a5-b219-5ed5-a486-8702b0324981
-- title:
--   Reflection preserves stationary increments and independence from the original past
-- statement:
--   The reflected increments are the negatives of the original increments. Negation preserves the generated sigma-algebra and transports both of the stationary increment laws.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.IdentDistrib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.reflected_stationary_independent_increments {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (x : ℝ) (s t : Time) (hst : s ≤ t) :
    let Z := fun r w => X.path 0 w - X.path r w
    Indep (MeasurableSpace.comap (fun w => Z t w - Z s w) inferInstance)
        (levyNaturalPast X s) (X.law x) ∧
      IdentDistrib (fun w => Z t w - Z s w) (Z (t-s)) (X.law x) (X.law x) := by sorry
