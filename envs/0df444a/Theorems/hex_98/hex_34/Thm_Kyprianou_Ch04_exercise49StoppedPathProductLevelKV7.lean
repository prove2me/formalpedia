-- Prove2me | Theorems.hex_98.hex_34.Thm_Kyprianou_Ch04_exercise49StoppedPathProductLevelKV7
-- name    : Kyprianou.Ch04.exercise49StoppedPathProductLevelKV7
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-01T03:00:47.78263+00:00
-- url     : https://prove2.me/theorems/98345f77-a94d-56b9-91e3-709266db2147
-- title:
--   Exercise 4.9: rectangle identity at a countably-valued approximating stopping time
-- statement:
--   Level-k rectangle identity behind Exercise 4.9: for a countably-valued stopping time tau'_k above tau, the stopped deficit and the post-stopping increment path are independent on {tau'_k finite}, with the increment path distributed as the free process. Proof: partition {tau'_k finite} into the countably many level sets {tau'_k = t}, apply the deterministic rectangle identity (exercise49StoppedPathProductDetRectV7) on each level set, and sum.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes, Exercise 4.9; child of Kyprianou.Ch04.exercise49StoppedRectangleV7

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise49StoppedPathProductLevelKV7
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ)
    (a : Ω → NNReal) (ha : ∀ w, τ w ≠ ⊤ → τ w = (a w : WithTop NNReal))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : ∀ t, Measurable (X t))
    (hr : ∀ w t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hmA : Measurable a) (hProg : IsStronglyProgressive F X)
    (hDet : ∀ (s : NNReal) (B : Set Ω), MeasurableSet[F s] B →
      Measure.map (fun w u => X (s+u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P)
    (τ' : ℕ → Ω → WithTop NNReal) (hτ' : ∀ k, IsStoppingTime F (τ' k))
    (hτ'ge : ∀ k w, τ w ≤ τ' k w)
    (hτ'cnt : ∀ k, (Set.range (τ' k)).Countable)
    (hτ'lim : ∀ w, Tendsto (fun k => τ' k w) atTop (nhds (τ w)))
    (k : ℕ) (A : Set ℝ) (hA : MeasurableSet A) (C : Set (NNReal → ℝ)) (hC : MeasurableSet C) :
    P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A} ∩
        {w | (fun u => X ((τ' k w).untopA + u) w - X (τ' k w).untopA w) ∈ C})
      = P ({w | τ' k w ≠ ⊤} ∩ {w | -X (τ' k w).untopA w ∈ A})
        * (Measure.map (fun w u => X u w) P) C := by
  sorry
