-- Prove2me | Theorems.hex_a3.hex_e6.Thm_GlobalTheory_SW_DblPair_comm_proj
-- name    : GlobalTheory.SW.DblPair.comm_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:31.614381+00:00
-- url     : https://prove2.me/theorems/a3e67d19-0b48-50eb-a5ff-e58ac57c40f4
-- title:
--   Dbl Pair: comm proj
-- statement:
--   The Dbl Pair construction uses the comm proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/MapConjInv.lean#L79-L99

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

theorem GlobalTheory.SW.DblPair.comm_proj (hP : P * P = P) (hPt : Pᵀ = P) (hG : G * Gi = 1) (hx₁ : x₁.det ≠ 0)
    (hx₂ : x₂.det ≠ 0) :
    anti G P x₁ x₂ * Gi * (lin G P x₁ x₂)ᵀ * P = P * (anti G P x₁ x₂ * Gi * (lin G P x₁ x₂)ᵀ) := by sorry
