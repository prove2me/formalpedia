-- Prove2me | Theorems.hex_6a.hex_ff.Thm_GlobalTheory_SW_DblPer_anti_coord
-- name    : GlobalTheory.SW.DblPer.anti_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:48:20.223783+00:00
-- url     : https://prove2.me/theorems/6aff09e5-2e5e-44df-82e6-872e6b0ad2e2
-- title:
--   Dbl Per: anti coord
-- statement:
--   The Dbl Per construction uses the anti coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L151-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ConjKappa.lean#L151-L175

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHnStatement
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblPer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem GlobalTheory.SW.DblPer.anti_coord (x₁ x₂ : Frame X.Ψ r) (τ : X.Ψ) (v₁ v₂ : Fin r → E) :
    (fun a : Fin r => if (a : ℕ) < X.p0 then per X x₁ v₁ (τ, a) else conj (per X x₂ v₂ (τ, a))) =
      (2⁻¹ : ℂ) • (aAnti X x₁ x₂ τ *ᵥ (star (Data.emb τ.1 v₁) + star (Data.emb τ.1 v₂)) -
        (dg X * aAnti X x₁ x₂ τ) *ᵥ (star (Data.emb τ.1 v₁) - star (Data.emb τ.1 v₂))) := by sorry
