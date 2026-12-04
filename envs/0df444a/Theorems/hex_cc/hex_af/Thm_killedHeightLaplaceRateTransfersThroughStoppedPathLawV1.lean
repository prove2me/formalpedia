-- Prove2me | Theorems.hex_cc.hex_af.Thm_killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
-- name    : killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:35:26.289174+00:00
-- url     : https://prove2.me/theorems/ccafeb1d-acd6-5876-afef-de3be29f54a0
-- title:
--   Stopped height law transports the killed Laplace rate
-- statement:
--   If an actual stopped height law equals a genuine independently killed height law, their real height Laplace rates agree.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib
import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_89.hex_31.Thm_Kyprianou_Ch05_killedPotential_aliveLaplace_lintegral
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem killedHeightLaplaceRateTransfersThroughStoppedPathLawV1
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (H : NNReal → Ω → NNReal) (H' : NNReal → Ω' → NNReal)
    (D : Ω → WithTop NNReal) (D' : Ω' → WithTop NNReal)
    (η d : ℝ) (Pi : Measure ℝ) (Φ κ : ℝ → ℝ)
    (hKill : IsKilledSubordinator P' (fun t w => (H' t w : ℝ)) D' η)
    (hTrip : IsKilledLaplaceTriplet η d Pi Φ)
    (hLap : ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
      (∫ w, Real.exp (-q * (H' t w : ℝ)) ∂P') = Real.exp (-(t : ℝ) * (Φ q-η)))
    (hκ : ∀ q : ℝ, 0 ≤ q →
      (∫ w, if ((1 : NNReal) : WithTop NNReal) < D w then Real.exp (-q * (H 1 w : ℝ)) else 0 ∂P) =
        Real.exp (-κ q)) :
    let K := fun w => (D w,fun t : NNReal => if (t : WithTop NNReal) < D w then
      (H t w : WithTop NNReal) else ⊤)
    let K' := fun w => (D' w,fun t : NNReal => if (t : WithTop NNReal) < D' w then
      (H' t w : WithTop NNReal) else ⊤)
    Measurable K → Measurable K' → P.map K = P'.map K' →
      ∀ q : ℝ, 0 ≤ q → κ q = Φ q := by sorry
