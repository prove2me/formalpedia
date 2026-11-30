-- Prove2me | Theorems.hex_7e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_form_le_rho_62b996ac9902
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_form_le_rho_62b996ac9902
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:23:38.054021+00:00
-- url     : https://prove2.me/theorems/7e54c6e8-0e3f-496d-a78d-a8fbb63d1b77
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich form le rho 62b996ac9902: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich form le rho 62b996ac9902
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich form le rho 62b996ac9902 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sandwich form le rho 62b996ac9902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResChiSandwichLower.lean#L32-L39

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_form_le_rho_62b996ac9902 {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {e : Fin (D + 1) → Ix κ}
    (hfr : IsProjFrame x e) (hFS : IsPullFS x e m) (k : ℕ) (f : MvPolynomial (Ix κ) ℂ) (hf : f.IsHomogeneous k) :
    ∃ S : ℝ, ∀ z ∈ pts (coordIdeal ℤ x), ‖eval z f‖ ≤ S * m.ρ z ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSandwich».«form_le_rho» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_form_le_rho_62b996ac9902
