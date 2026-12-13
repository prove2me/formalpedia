-- Prove2me | Theorems.hex_7c.hex_9e.Thm_RefractedLevy2010_Bridges_canonicalBVRefractionFamily
-- name    : RefractedLevy2010.Bridges.canonicalBVRefractionFamily
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:03.710271+00:00
-- url     : https://prove2.me/theorems/7c9e5783-5164-5f90-8a2e-f1c048a7883f
-- title:
--   Canonical bounded-variation refraction family
-- statement:
--   Construct jointly measurable actual refracted solutions on the common canonical driver law.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.canonicalBVRefractionFamily {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : Standing X δ) (hBV : X.BoundedVariation) :
    ∃ (S : Set (ℝ≥0 → ℝ)) (Q : Measure S) (J : Ω → S)
      (V : ℝ → ℝ≥0 → S → ℝ),
      Measurable J ∧ Q = P.map J ∧
      (∀ ω t, (J ω).1 t = X.X t ω) ∧
      (∀ ω s, (fun t : ℝ≥0 => X.X (s+t) ω-X.X s ω) ∈ S) ∧
      Measurable (fun p : ℝ × ℝ≥0 × S => V p.1 p.2.1 p.2.2) ∧
      (∀ᵐ i ∂Q, ∀ (y : ℝ) (t : ℝ≥0), V y t i = y+i.1 t -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < V y s.toNNReal i then (1 : ℝ) else 0))  := by sorry
