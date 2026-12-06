-- Prove2me | Theorems.hex_aa.hex_96.Thm_Kyprianou_Ch09_McKean_sourceActualRestart
-- name    : Kyprianou.Ch09.McKean.sourceActualRestart
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:56:55.75858+00:00
-- url     : https://prove2.me/theorems/aa967323-4a9c-5e32-b7e3-902d80d6fa4b
-- title:
--   Actual Lévy restart at an independent exponential horizon
-- statement:
--   After an arbitrary admissible finite stopping time that precedes the independent horizon, the shifted Lévy path and residual horizon have the fresh original product law, with the usual exponential survival factor.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_9f.hex_ef.Thm_Kyprianou_Ch09_McKean_actualHorizonPushforward
import Theorems.hex_e0.hex_59.Thm_Kyprianou_Ch09_McKean_jointRestartKernel
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Actual source Lévy restart at any admissible extended stop, evaluated
in the genuine horizon law. On inherited surviving samples, the remaining
path and horizon are fresh; the right-hand law integrates over the actual
original process and clock law independently. -/

theorem Kyprianou.Ch09.McKean.sourceActualRestart {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : SourceModel P X F)
    (e : E → WithTop ℝ≥0) (q : ℝ) (he : AEMeasurable e ν)
    (hE : ExponentialHorizon ν q e)
    (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleStop F τ)
    (H : ((ℝ≥0 × ℝ) × (ℝ≥0 → ℝ)) × WithTop ℝ≥0 → ℝ≥0∞)
    (hH : Measurable H) :
    let T := fun ω => (τ ω).untopD (0 : ℝ≥0)
    let U := fun ω => (T ω, X (T ω) ω)
    let Z := fun ω u => X (T ω + u) ω - X (T ω) ω
    let P' := P.restrict {ω | τ ω ≠ ⊤}
    let M := ν.map e
    let B := {p : Ω × WithTop ℝ≥0 | (T p.1 : WithTop ℝ≥0) < p.2}
    (∫⁻ p, B.indicator (fun r => H ((U r.1,Z r.1),
      r.2 - (T r.1 : WithTop ℝ≥0))) p ∂(P'.prod M)) =
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-q*(T ω : ℝ))) *
      (∫⁻ r : Ω × WithTop ℝ≥0, H ((U ω, fun s => X s r.1), r.2) ∂(P.prod M)) ∂P' := by sorry
