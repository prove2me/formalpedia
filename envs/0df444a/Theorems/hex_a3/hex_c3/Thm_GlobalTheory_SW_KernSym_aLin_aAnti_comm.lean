-- Prove2me | Theorems.hex_a3.hex_c3.Thm_GlobalTheory_SW_KernSym_aLin_aAnti_comm
-- name    : GlobalTheory.SW.KernSym.aLin_aAnti_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:44:42.922128+00:00
-- url     : https://prove2.me/theorems/a3c3f1a4-d527-59dc-a263-2a6950b57c3c
-- title:
--   Kern Sym: a Lin a Anti comm
-- statement:
--   The Kern Sym construction uses the a Lin a Anti comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L271-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L271-L293

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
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
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
variable {X}

theorem GlobalTheory.SW.KernSym.aLin_aAnti_comm {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) (τ : X.Ψ) :
    aLin X x₁ x₂ τ * (X.Gm.map τ.1)ᵀ⁻¹ * (aAnti X x₁ x₂ τ)ᵀ * -sgnM X =
      -sgnM X * (aLin X x₁ x₂ τ * (X.Gm.map τ.1)ᵀ⁻¹ * (aAnti X x₁ x₂ τ)ᵀ) := by sorry
