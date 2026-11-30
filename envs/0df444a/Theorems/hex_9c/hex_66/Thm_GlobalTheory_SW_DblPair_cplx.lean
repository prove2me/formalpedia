-- Prove2me | Theorems.hex_9c.hex_66.Thm_GlobalTheory_SW_DblPair_cplx
-- name    : GlobalTheory.SW.DblPair.cplx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:33.847135+00:00
-- url     : https://prove2.me/theorems/9c662d98-b121-5f43-abef-22231917b72d
-- title:
--   Dbl Pair: cplx
-- statement:
--   The Dbl Pair construction uses the cplx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L101-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L101-L166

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

theorem GlobalTheory.SW.DblPair.cplx (hP : P * P = P) (hPt : Pᵀ = P) (hGh : Gᴴ = G) (hG : G * Gi = 1) (hc : c ≠ 0)
    (hc' : star c = -c) (hx₁ : x₁.det ≠ 0) (hx₂ : x₂.det ≠ 0) (h₁ : g₁ * u₁ = 1)
    (h₂ : g₂ * u₂ = 1) (hg₁ : g₁ᵀ * G * g₁.map conj = G) (hg₂ : g₂ᵀ * G * g₂.map conj = G)
    (hL : (lin G P x₁ x₂).det ≠ 0) (hA : (anti G P x₁ x₂).det ≠ 0)
    {S Z : Matrix (Fin r) (Fin r) ℂ}
    (hS : S = (lin G P x₁ x₂)⁻¹ * (1 - (2 : ℂ) • P) * lin G P x₁ x₂) (hZ : Z = c • (Sᵀ * G)) :
    ∃ M M' : Matrix (Fin r) (Fin r) ℂ, lin G P (g₁ * x₁) (g₂ * x₂) = lin G P x₁ x₂ * M ∧
      anti G P (g₁ * x₁) (g₂ * x₂) = anti G P x₁ x₂ * M' ∧
      ((2 * c)⁻¹ • (Gi * (u₁ᵀ - u₂ᵀ))) * Z + (2 : ℂ)⁻¹ • (Gi * (u₁ᵀ + u₂ᵀ) * G) = Gi * Mᵀ * G ∧
      Z * ((2 * c)⁻¹ • (Gi * (u₁ᵀ - u₂ᵀ)))ᴴ + ((2 : ℂ)⁻¹ • (Gi * (u₁ᵀ + u₂ᵀ) * G))ᴴ =
        G * M' * Gi ∧
      ((2 : ℂ)⁻¹ • (u₁ᵀ + u₂ᵀ)) * Z + (c / 2) • ((u₁ᵀ - u₂ᵀ) * G) = c • ((S * M)ᵀ * G) := by sorry
