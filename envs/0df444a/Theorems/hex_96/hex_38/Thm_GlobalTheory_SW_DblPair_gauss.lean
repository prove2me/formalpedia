-- Prove2me | Theorems.hex_96.hex_38.Thm_GlobalTheory_SW_DblPair_gauss
-- name    : GlobalTheory.SW.DblPair.gauss
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:56.430796+00:00
-- url     : https://prove2.me/theorems/963843dc-06af-5be8-9c65-def2ba003711
-- title:
--   Dbl Pair: gauss
-- statement:
--   The Dbl Pair construction uses the gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L168-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L168-L194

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

theorem GlobalTheory.SW.DblPair.gauss {C D Z Y' : Matrix (Fin r) (Fin r) ℂ} (h : C * Dᴴ = D * Cᴴ)
    (hQ : (C * Z + D).det ≠ 0) (hQ' : (Z * Cᴴ + Dᴴ).det ≠ 0) (hY : (imH Z).det ≠ 0)
    (hI : (C * Z + D)ᴴ * Y' * (C * Z + D) = imH Z) :
    (C * Z + D)⁻¹ * Y'⁻¹ * (Z * Cᴴ + Dᴴ)⁻¹ + (2 * I) • ((C * Z + D)⁻¹ * C) = (imH Z)⁻¹ := by sorry
