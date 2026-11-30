-- Prove2me | Theorems.hex_95.hex_70.Thm_GlobalTheory_SW_hasSum_setIntegral_of_ae_existsUnique
-- name    : GlobalTheory.SW.hasSum_setIntegral_of_ae_existsUnique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:47:14.951128+00:00
-- url     : https://prove2.me/theorems/9570beae-d2d7-5564-b01d-63dac0115b3c
-- title:
--   SW: has Sum set Integral of ae exists Unique
-- statement:
--   The SW construction uses the has Sum set Integral of ae exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableTsumOfSummableIntegralNorm.lean#L49-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/IntegrableTsumOfSummableIntegralNorm.lean#L49-L65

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

theorem GlobalTheory.SW.hasSum_setIntegral_of_ae_existsUnique {ι Y E : Type} [Countable ι] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) (S : ι → Set Y) (hS : ∀ i, MeasurableSet (S i))
    (hu : ∀ᵐ y ∂μ, ∃! i, y ∈ S i) (f : Y → E) (hf : Integrable f μ) :
    HasSum (fun i => ∫ y in S i, f y ∂μ) (∫ y, f y ∂μ) := by sorry
