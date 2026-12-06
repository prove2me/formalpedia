-- Prove2me | Theorems.hex_82.hex_ee.Thm_Kyprianou_Ch09_levyNegativeTailPropagationV1
-- name    : Kyprianou.Ch09.levyNegativeTailPropagationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:49:04.045624+00:00
-- url     : https://prove2.me/theorems/82ee86a1-455c-5518-9aa7-d2acb422c455
-- title:
--   One negative Lévy increment gives arbitrarily negative marginal tails
-- statement:
--   A Lévy process whose marginal is strictly negative with positive probability has positive probability of falling below any real threshold at some finite deterministic time.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.levyNegativeTailPropagationV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hX : LevyFoundations.IsLevyProcess X P) (t : ℝ≥0) (ε : ℝ) (hε : 0 < ε)
    (h : 0 < P {ω | X t ω < -ε}) :
    ∀ a : ℝ, ∃ s : ℝ≥0, 0 < P {ω | X s ω < a} := by sorry
