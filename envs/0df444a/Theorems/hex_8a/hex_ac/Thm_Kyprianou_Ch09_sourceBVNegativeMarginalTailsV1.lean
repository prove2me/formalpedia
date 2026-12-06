-- Prove2me | Theorems.hex_8a.hex_ac.Thm_Kyprianou_Ch09_sourceBVNegativeMarginalTailsV1
-- name    : Kyprianou.Ch09.sourceBVNegativeMarginalTailsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:37:54.829961+00:00
-- url     : https://prove2.me/theorems/8aac5d66-ca5a-524f-80d3-e627305298da
-- title:
--   Negative tails of the actual bounded-variation source model
-- statement:
--   A positive-mean claims component in a genuine drift-minus-claims Lévy process gives arbitrarily negative marginal tails at positive deterministic times.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_fe.hex_72.Thm_Kyprianou_Ch09_bvSubordinatorLossFromActualExponentV1
import Theorems.hex_ab.hex_b7.Thm_Kyprianou_Ch09_strictJumpLaplaceLossDoubleV1
import Theorems.hex_c0.hex_4a.Thm_Kyprianou_Ch09_negativeIncrementFromStrictJumpLossV1
import Theorems.hex_6b.hex_53.Thm_Kyprianou_Ch09_positiveFixedNegativeTailV1
import Theorems.hex_82.hex_ee.Thm_Kyprianou_Ch09_levyNegativeTailPropagationV1

open MeasureTheory Set Kyprianou.Ch09
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.sourceBVNegativeMarginalTailsV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X S : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ)
    (hX : B1.SourceModel P X F) (hBV : B1.IsBVNegativeLevy P X ψ d S Jm)
    (hm : Integrable (S 1) P) (hp : 0 < ∫ ω, S 1 ω ∂P) :
    ∀ a < 0, ∃ t : ℝ≥0, 0 < t ∧ 0 < P {ω | X t ω < a} := by sorry
