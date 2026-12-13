-- Prove2me | Theorems.hex_9a.hex_39.Thm_RefractedLevy2010_Bridges_refractedBVStoppedFutureLaw
-- name    : RefractedLevy2010.Bridges.refractedBVStoppedFutureLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:45:19.749526+00:00
-- url     : https://prove2.me/theorems/9a398885-dd17-5f9d-a0ea-ea2a89d7bcbd
-- title:
--   Stopped state and canonical refraction future product law
-- statement:
--   Use independence of the whole shifted Lévy path on the finite stopped event and lift to admissible paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.refractedBVStoppedFutureLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) :
    ∃ (S : Set (ℝ≥0 → ℝ)) (Q : Measure S) (J : Ω → S)
      (V : ℝ → ℝ≥0 → S → ℝ),
      Measurable J ∧ Q = P.map J ∧
      (∀ ω t, (J ω).1 t = X.X t ω) ∧
      Measurable (fun p : ℝ × ℝ≥0 × S => V p.1 p.2.1 p.2.2) ∧
      (∀ᵐ i ∂Q, ∀ (y : ℝ) (t : ℝ≥0), V y t i = y+i.1 t -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal i then (1 : ℝ) else 0)) ∧
      ∀ (x : ℝ) (U : ℝ≥0 → Ω → ℝ), IsSolution X δ b x U →
      ∀ (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T) (A : Set Ω),
        MeasurableSet[hT.measurableSpace] A → (∀ ω ∈ A, T ω < ∞) →
        let B := fun ω => ((T ω).toNNReal,stoppedValue U T ω)
        (P.restrict A).map (fun ω => (B ω,fun s : ℝ≥0 => U ((T ω).toNNReal+s) ω)) =
          (((P.restrict A).map B).prod Q).map
            (fun z : (ℝ≥0 × ℝ) × S => (z.1,fun s : ℝ≥0 => V z.1.2 s z.2))  := by sorry
