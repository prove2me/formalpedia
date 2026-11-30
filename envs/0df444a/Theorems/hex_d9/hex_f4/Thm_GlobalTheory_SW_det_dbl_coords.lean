-- Prove2me | Theorems.hex_d9.hex_f4.Thm_GlobalTheory_SW_det_dbl_coords
-- name    : GlobalTheory.SW.det_dbl_coords
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:46:53.77701+00:00
-- url     : https://prove2.me/theorems/d9f498a2-6dec-5d74-8183-8c306c8c147e
-- title:
--   SW: det dbl coords
-- statement:
--   The SW construction uses the det dbl coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetDoubledCoordinatesToRationalCoords.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DetDoubledCoordinatesToRationalCoords.lean#L58-L92

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical

theorem GlobalTheory.SW.det_dbl_coords : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : _root_.ReciprocityTheory.ChartRestriction.G.FD.Data E r) (g : ℕ) (idx : Fin g ≃ X.Ψ × Fin r) (e : (Fin g ⊕ Fin g) ≃ _root_.GlobalTheory.SW.QI E r), ∃ c : ℂ, ∀ x₁ x₂ : _root_.ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r, ∃ L : Matrix (_root_.GlobalTheory.SW.QI E r) (Fin g ⊕ Fin g) ℂ, (L.submatrix e id).det = c * ∏ τ : X.Ψ, ((_root_.GlobalTheory.SW.aLin X x₁ x₂ τ).det * (_root_.GlobalTheory.SW.aAnti X x₁ x₂ τ).det)⁻¹ ∧ ∀ (n : ℕ) (z₁ w : Fin n → Fin g → ℂ) (k : Fin n), _root_.GlobalTheory.SW.zetaOf X.Ψ (_root_.GlobalTheory.SW.dblz X idx x₁ x₂ z₁ w) (_root_.GlobalTheory.SW.dblz' X idx x₁ x₂ z₁ w) k = L *ᵥ Sum.elim (z₁ k) (w k) := by sorry
