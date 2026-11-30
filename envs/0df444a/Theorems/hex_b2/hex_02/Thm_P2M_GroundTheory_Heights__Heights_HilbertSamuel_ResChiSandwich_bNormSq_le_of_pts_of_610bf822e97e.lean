-- Prove2me | Theorems.hex_b2.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_bNormSq_le_of_pts_of_610bf822e97e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_bNormSq_le_of_pts_of_610bf822e97e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:39.235792+00:00
-- url     : https://prove2.me/theorems/b20213f3-a781-5b6d-afeb-dc9fd4ca0140
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich b Norm Sq le of pts of 610bf822e97e: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich b Norm Sq le of pts of 610b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich b Norm Sq le of pts of 610bf822e97e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich b Norm Sq le of pts of 610bf822e97e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean#L19-L30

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_bNormSq_le_of_pts_of_610bf822e97e {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    [IsProbabilityMeasure μ] (hcar : μ (pts (coordIdeal ℤ x))ᶜ = 0) {n r : ℕ}
    (s : Fin r → (Ix κ → ℂ) → ℂ) (c : Fin r → ℂ) {B : ℝ}
    (h : ∀ z ∈ pts (coordIdeal ℤ x), ‖∑ j, c j * s j z‖ ^ 2 * wgt m n z ≤ B) :
    bNormSq μ s (wgt m n) c ≤ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSandwich».«bNormSq_le_of_pts_of» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_bNormSq_le_of_pts_of_610bf822e97e
