-- Prove2me | Theorems.hex_49.hex_94.Thm_P2M_GroundTheory_Heights__Heights_PtsSumMeasurableWeight_aestronglyMeasurable_fibreSum_of_lifts_1ef0dca679ca
-- name    : P2M_GroundTheory_Heights__Heights_PtsSumMeasurableWeight_aestronglyMeasurable_fibreSum_of_lifts_1ef0dca679ca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:17.296528+00:00
-- url     : https://prove2.me/theorems/49941168-b1db-510f-a02c-b62e50cf500d
-- title:
--   P2 M Ground Theory Heights  Heights Pts Sum Measurable Weight aestrongly Measurable fibre Sum of lifts 1ef0dca679ca: P2 M Ground Theory Heights  Heights Pts Sum Measurable Weight aestrongly Measurable
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Sum Measurable Weight aestrongly Measurable fibre Sum of lifts 1ef0dca679ca construction uses the P2 M Ground Theory Heights  Heights Pts Sum Measurable Weight aestrongly Measurable fibre Sum of lifts 1ef0dca679ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PtsSumMeasurableWeightA.lean#L13-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PtsSumMeasurableWeightA.lean#L13-L126

import Mathlib
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_56.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableWeightA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_PtsSumMeasurableWeight_aestronglyMeasurable_fibreSum_of_lifts_1ef0dca679ca
    {P : Ideal (MRing ι)} {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ) (F : ℝ → ℝ)
    (hF : Measurable F) (hF0 : F 0 = 0) (hfin : ∀ y, (fibre P Ψ y).Finite)
    (B : ℕ → Set (Fin e → ℂ)) (γ : ℕ → (Fin e → ℂ) → (Σ k, ι k) → ℂ) (hBo : ∀ m, IsOpen (B m))
    (hlift : ∀ m, ∀ y ∈ B m, DifferentiableAt ℂ (γ m) y ∧ γ m y ∈ mcPts P ∧
      Ψ (segre (γ m y)) = Fin.cons 1 y)
    (hcov : ∀ y w γ', IsSheet P Ψ y w γ' → ∃ m, y ∈ B m ∧ segre (γ m y) = w)
    (dens : ℕ → (Fin e → ℂ) → ℝ) (hdm : ∀ m, Measurable (dens m))
    (hdens : ∀ m, ∀ y ∈ B m, dens m y = g (γ m y) * maDensity (fun j y' => φ j (γ m y')) y)
    (hind : ∀ᵐ y, ∀ w γ₁ γ₂, IsSheet P Ψ y w γ₁ → IsSheet P Ψ y w γ₂ →
      g (γ₁ y) * maDensity (fun j y' => φ j (γ₁ y')) y =
        g (γ₂ y) * maDensity (fun j y' => φ j (γ₂ y')) y) :
    AEStronglyMeasurable (fun y => ∑ᶠ w ∈ fibre P Ψ y, F (sheetDensity P Ψ φ g y w)) volume := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSumMeasurableWeight».«aestronglyMeasurable_fibreSum_of_lifts» := P2M_GroundTheory_Heights__Heights_PtsSumMeasurableWeight_aestronglyMeasurable_fibreSum_of_lifts_1ef0dca679ca
