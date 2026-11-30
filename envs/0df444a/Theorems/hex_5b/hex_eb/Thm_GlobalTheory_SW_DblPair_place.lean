-- Prove2me | Theorems.hex_5b.hex_eb.Thm_GlobalTheory_SW_DblPair_place
-- name    : GlobalTheory.SW.DblPair.place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:43:47.08374+00:00
-- url     : https://prove2.me/theorems/5beb57fe-76d4-5a27-9e97-a8fa148a03d2
-- title:
--   Dbl Pair: place
-- statement:
--   The Dbl Pair construction uses the place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L335-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L335-L375

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPair.place {γ₁ γ₂ : GL (Fin r) E} (h₁ : IsUn X γ₁) (h₂ : IsUn X γ₂) {x₁ x₂ : Frame X.Ψ r}
    (hx₁ : x₁ ∈ X.dom) (hx₂ : x₂ ∈ X.dom) (τ : X.Ψ) (hL : (aLin X x₁ x₂ τ).det ≠ 0)
    (hA : (aAnti X x₁ x₂ τ).det ≠ 0) :
    ∃ M M' : Matrix (Fin r) (Fin r) ℂ, aLin X (lact γ₁ x₁) (lact γ₂ x₂) τ = aLin X x₁ x₂ τ * M ∧
      aAnti X (lact γ₁ x₁) (lact γ₂ x₂) τ = aAnti X x₁ x₂ τ * M' ∧
      X.Gm.map τ.1 * hDen X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ = Mᵀ * X.Gm.map τ.1 ∧
      hDen' X.Ψ (iota X γ₁ γ₂) (dblZ X x₁ x₂) τ * X.Gm.map τ.1 = X.Gm.map τ.1 * M' ∧
      (iota X γ₁ γ₂).toBlocks₁₁.map τ.1 * dblZ X x₁ x₂ τ + (iota X γ₁ γ₂).toBlocks₁₂.map τ.1 =
        (τ.1 X.κ0 / 4) • (((aLin X x₁ x₂ τ)⁻¹ *
          Matrix.diagonal (fun a : Fin r => (-(sgn X.p0 a : ℝ) : ℂ)) * aLin X x₁ x₂ τ * M)ᵀ *
          X.Gm.map τ.1) := by sorry
