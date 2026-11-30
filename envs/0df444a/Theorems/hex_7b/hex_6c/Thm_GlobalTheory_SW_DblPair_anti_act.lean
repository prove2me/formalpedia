-- Prove2me | Theorems.hex_7b.hex_6c.Thm_GlobalTheory_SW_DblPair_anti_act
-- name    : GlobalTheory.SW.DblPair.anti_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:43:58.105906+00:00
-- url     : https://prove2.me/theorems/7b6cfe62-ba56-5107-9525-bff113cb8e60
-- title:
--   Dbl Pair: anti act
-- statement:
--   The Dbl Pair construction uses the anti act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L68-L77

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
variable {r : ℕ}
variable {G Gi P x₁ x₂ g₁ g₂ u₁ u₂ : Matrix (Fin r) (Fin r) ℂ} {c : ℂ}

theorem GlobalTheory.SW.DblPair.anti_act (hP : P * P = P) (h₁ : g₁ * u₁ = 1) (h₂ : g₂ * u₂ = 1)
    (hg : g₁ᵀ * G * g₁.map conj = G) :
    anti G P (g₁ * x₁) (g₂ * x₂) =
      P * anti G P x₁ x₂ * u₁.map conj + (1 - P) * anti G P x₁ x₂ * u₂.map conj := by sorry
