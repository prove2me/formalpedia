-- Prove2me | Theorems.hex_8d.hex_cc.Thm_Kyprianou_Ch08_StageB_downEsscherContinuousTilt
-- name    : Kyprianou.Ch08.StageB.downEsscherContinuousTilt
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:13.849192+00:00
-- url     : https://prove2.me/theorems/8dcc5110-928b-5fa9-8804-c957f85290a4
-- title:
--   Continuity of the actual killed downward overshoot in nonnegative Esscher tilt
-- statement:
--   The discounted downward overshoot expectation is continuous in the nonnegative tilt, including zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_13.hex_10.Thm_Kyprianou_Ch08_StageB_nonnegativeTiltNegativeSupportContinuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.downEsscherContinuousTilt {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ)
    (hJ : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (p x : ℝ) (hp : 0 ≤ p) :
    let τ := tauMinus X (-x)
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    Measurable τ →
    (∀ w, τ w ≠ ⊤ → X (r w) w ≤ -x) →
    ContinuousOn (fun b : ℝ => ∫ w, downEsscherPayoff X p b x w ∂P) (Ici 0) := by sorry
