-- Prove2me | Theorems.hex_ae.hex_9b.Thm_nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
-- name    : nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:36:27.42069+00:00
-- url     : https://prove2.me/theorems/ae9bc660-5bd9-54d9-a127-02a095ef5c89
-- title:
--   nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
-- statement:
--   Automatically extracted helper theorem nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1 from oversized parent candidate 0af47b713d5aa28acf37edcb68c588c338e676f789f0e4f87a56b4f27f4f3f41.
-- source:
--   candidate-decomposition:1d4f1d83-6419-58ca-9174-dbc056faab21:0af47b713d5aa28acf37edcb68c588c338e676f789f0e4f87a56b4f27f4f3f41

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem nonnegativeCharacteristicRealPartIntegrableIffLocalMassBoundV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hPos : ∀ θ : ℝ, 0 ≤ (charFun M θ).re) :
    Integrable (fun θ : ℝ => (charFun M θ).re) volume ↔
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ,
      ENNReal.ofReal ((2:ℝ)^n) * M {x | |x| ≤ (((2:ℝ)^n)⁻¹)} ≤ C := by sorry
