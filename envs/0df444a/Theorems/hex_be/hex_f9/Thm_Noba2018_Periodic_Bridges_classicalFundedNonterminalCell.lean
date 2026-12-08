-- Prove2me | Theorems.hex_be.hex_f9.Thm_Noba2018_Periodic_Bridges_classicalFundedNonterminalCell
-- name    : Noba2018.Periodic.Bridges.classicalFundedNonterminalCell
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:19.533685+00:00
-- url     : https://prove2.me/theorems/bef9fc1d-7921-55dc-a6fd-dad7a5e0bc9d
-- title:
--   ClassicalFundedNonterminalCell
-- statement:
--   Control the actual funded dividend strategy on bounded stopped intervals, keeping the correct left payment at ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

theorem Noba2018.Periodic.Bridges.classicalFundedNonterminalCell (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hD : IsAdmissible X x D) (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω)
    (δ R q : ℝ) (hδ : 0 ≤ δ) (hR : x + δ + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z) :
    let a := rightLimit D s ω
    let b := rightLimit D t ω
    let pre := x + δ + X.X t ω - a
    let post := x + δ + X.X t ω - b
    0 ≤ a ∧ a ≤ b ∧ post ∈ Icc 0 R ∧ pre ∈ Icc 0 R ∧
      Real.exp (-(q * (t : ℝ))) * (b - a) ≤
        Real.exp (-(q * (t : ℝ))) * (w pre - w post) := by sorry
