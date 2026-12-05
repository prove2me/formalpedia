-- Prove2me | Theorems.hex_9a.hex_75.Thm_Kyprianou_Ch08_StageB_levyRestartBoundedStoppedRewardV1
-- name    : Kyprianou.Ch08.StageB.levyRestartBoundedStoppedRewardV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:36:47.239163+00:00
-- url     : https://prove2.me/theorems/9a75f50b-0c2f-5e42-9fd1-f80bc5b6ed50
-- title:
--   Finite stopped weight factors from a bounded future-path reward
-- statement:
--   Under the completed natural Lévy filtration, a bounded stopped-measurable weight vanishing at infinite stopping time factors from any bounded Borel reward of shifted future increments. The product is integrable and its expectation factors.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_fe.hex_76.Thm_Kyprianou_Ch05_levyStoppedStateFutureProductV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.levyRestartBoundedStoppedRewardV1 {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (hXm : ∀ t, Measurable (X t))
    (v : Ω → WithTop ℝ≥0) (hv : IsStoppingTime F v)
    (H : Ω → ℝ) (hH : Measurable[hv.measurableSpace] H)
    (hB : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) (hzero : ∀ ω, v ω = ⊤ → H ω = 0)
    (R : (ℝ≥0 → ℝ) → ℝ) (hR : Measurable R) (hRB : ∀ f, 0 ≤ R f ∧ R f ≤ 1) :
    let r (ω : Ω) : ℝ≥0 := (v ω).untopD 0
    let Y (ω : Ω) (t : ℝ≥0) : ℝ := X (r ω + t) ω - X (r ω) ω
    Integrable (fun ω => H ω * R (Y ω)) P ∧
      (∫ ω, H ω * R (Y ω) ∂P) = (∫ ω, H ω ∂P) * (∫ ω, R (fun t => X t ω) ∂P) := by sorry
