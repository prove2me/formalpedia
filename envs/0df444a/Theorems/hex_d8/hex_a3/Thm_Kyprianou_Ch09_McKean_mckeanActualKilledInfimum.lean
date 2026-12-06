-- Prove2me | Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
-- name    : Kyprianou.Ch09.McKean.mckeanActualKilledInfimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:02.756637+00:00
-- url     : https://prove2.me/theorems/d8a36ef9-3952-5aae-b972-5de1bef719ca
-- title:
--   Measurability and sign of the actual McKean killed running infimum
-- statement:
--   For the source Lévy process and an a.e. measurable independent exponential horizon in the McKean admissible domain, the running infimum before the horizon is a.e. measurable on the product and is nonpositive almost surely. This includes the all-time infimum in the positive-drift zero-discount regime.
-- source:
--   Kyprianou (2006), Theorem 9.2 proof, pp. 243–244.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal

theorem Kyprianou.Ch09.McKean.mckeanActualKilledInfimum
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q K : ℝ)
    (hX : SourceModel P X F) (hClock : AEMeasurable e ν)
    (hK : 0 < K) (hDomain : McKeanDomain P ν X q e) :
    AEMeasurable (fun p : Ω × E => pathInfAt X (e p.2) p.1) (P.prod ν) ∧
    (∀ᵐ p : Ω × E ∂(P.prod ν), pathInfAt X (e p.2) p.1 ≤ 0) := by
  sorry
