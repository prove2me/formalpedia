-- Prove2me | Theorems.hex_91.hex_92.Thm_symmetricStableHitsEveryPointV1
-- name    : symmetricStableHitsEveryPointV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:24:49.119549+00:00
-- url     : https://prove2.me/theorems/9192628a-98e3-56ce-87a8-c59b01341068
-- title:
--   symmetricStableHitsEveryPointV1
-- statement:
--   Automatically extracted helper theorem symmetricStableHitsEveryPointV1 from oversized parent candidate 59523fd48846d77507082e84030c3e7c1c6fd5541d10ccf80df1d51fda2976fa.
-- source:
--   candidate-decomposition:e269fb01-2222-48a3-b0d1-0db169f1ea3b:59523fd48846d77507082e84030c3e7c1c6fd5541d10ccf80df1d51fda2976fa

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Tactic
open ProbabilityTheory MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem symmetricStableHitsEveryPointV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) (Ψ : ℝ → ℂ)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
      Complex.exp (-((t:ℝ):ℂ) * Ψ θ))
    (α c : ℝ) (hα₁ : 1 < α) (hα₂ : α < 2) (hc : 0 < c)
    (hStable : ∀ θ : ℝ, Ψ θ = ((c * |θ| ^ α : ℝ) : ℂ)) :
    ∀ x : ℝ, 0 < P {w : Ω | ∃ t : NNReal, 0 < t ∧ X t w = x} := by sorry
