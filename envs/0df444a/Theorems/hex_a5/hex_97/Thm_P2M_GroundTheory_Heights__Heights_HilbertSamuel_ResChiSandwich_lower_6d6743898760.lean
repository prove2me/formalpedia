-- Prove2me | Theorems.hex_a5.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_lower_6d6743898760
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_lower_6d6743898760
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:23:46.579135+00:00
-- url     : https://prove2.me/theorems/a597034a-603e-4d39-aa7a-d1bb49fd3fcf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich lower 6d6743898760: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich lower 6d6743898760
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich lower 6d6743898760 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich lower 6d6743898760 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean#L41-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean#L41-L208

import Mathlib
import Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
import Definitions.hex_cf.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
open MvPolynomial MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
  GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
open scoped ComplexOrder Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_lower_6d6743898760 {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m)
    [IsProbabilityMeasure μ] (hcar : μ (pts (coordIdeal ℤ x))ᶜ = 0)
    (hint : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b → ∀ i j,
      Integrable (fun z => starRingEnd ℂ (secFun (b i) z) * secFun (b j) z * (wgt m n z : ℂ)) μ)
    (hpd : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b →
      (bGram μ (fun k => secFun (b k)) (wgt m n)).PosDef) :
    ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, k + 1 ≤ n → ∀ (r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b →
      (projDeg x e : ℝ) * chiP D (n - k) - C * (n : ℝ) ^ D * Real.log (n + 1) ≤
        -(1 / 2) * Real.log (bGram μ (fun j => secFun (b j)) (wgt m n)).det.re := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSandwich».«lower» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_lower_6d6743898760
