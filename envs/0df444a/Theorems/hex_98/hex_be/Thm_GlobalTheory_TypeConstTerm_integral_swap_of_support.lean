-- Prove2me | Theorems.hex_98.hex_be.Thm_GlobalTheory_TypeConstTerm_integral_swap_of_support
-- name    : GlobalTheory.TypeConstTerm.integral_swap_of_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:30:56.436421+00:00
-- url     : https://prove2.me/theorems/98be0448-dfce-5016-96ef-4a57107f6eb0
-- title:
--   Type Const Term: integral swap of support
-- statement:
--   The Type Const Term construction uses the integral swap of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentConstantTermVanish.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentConstantTermVanish.lean#L44-L55

import Mathlib
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_9e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRepSubgroupEqZero
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_29.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemStdMaxParabolicOfBlockParabolicLeConjStatement
import Definitions.hex_93.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadicalStatement
import Definitions.hex_fd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ReductionMaxCompactInterConjRadicalContainsConjStatement
import Definitions.hex_16.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralCompactOpenTypeIdempotentUnipotentEqZeroStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
noncomputable section
open GlobalTheory GlobalTheory.TypeConstTerm

theorem GlobalTheory.TypeConstTerm.integral_swap_of_support : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (N : Subgroup G), IsClosed (N : Set G) →
    ∀ (ν : Measure N) [IsFiniteMeasureOnCompacts ν] (Φ : G → G → ℂ), Continuous (Function.uncurry Φ) →
    ∀ (C D : Set G), IsCompact C → IsCompact D → (∀ z u, Φ z u ≠ 0 → z ∈ C ∧ u ∈ D) →
    ∫ u : N, (∫ z, Φ z u ∂μ) ∂ν = ∫ z, (∫ u : N, Φ z u ∂ν) ∂μ := by sorry
