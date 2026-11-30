-- Prove2me | Theorems.hex_bb.hex_3d.Thm_GlobalTheory_SW_setIntegral_smul_of_measurePreserving
-- name    : GlobalTheory.SW.setIntegral_smul_of_measurePreserving
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:45:06.612417+00:00
-- url     : https://prove2.me/theorems/bb3d9ee0-c3a2-572b-94a2-40e40312736d
-- title:
--   SW: set Integral smul of measure Preserving
-- statement:
--   The SW construction uses the set Integral smul of measure Preserving property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableTsumOfSummableIntegralNorm.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableTsumOfSummableIntegralNorm.lean#L67-L81

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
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
open GlobalTheory GlobalTheory.SW

theorem GlobalTheory.SW.setIntegral_smul_of_measurePreserving {Γ Y E : Type} [Group Γ] [MeasurableSpace Y]
    [MulAction Γ Y] [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : Measure Y)
    (hν : ∀ γ : Γ, MeasurePreserving (fun y : Y => γ • y) ν ν) (γ : Γ) (D : Set Y) (g : Y → E) :
    ∫ y in D, g (γ • y) ∂ν = ∫ y in (fun y : Y => γ⁻¹ • y) ⁻¹' D, g y ∂ν := by sorry
