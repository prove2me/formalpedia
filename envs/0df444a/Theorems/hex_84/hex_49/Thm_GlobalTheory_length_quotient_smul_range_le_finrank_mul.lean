-- Prove2me | Theorems.hex_84.hex_49.Thm_GlobalTheory_length_quotient_smul_range_le_finrank_mul
-- name    : GlobalTheory.length_quotient_smul_range_le_finrank_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:03:15.383387+00:00
-- url     : https://prove2.me/theorems/8449d06c-f1b6-4190-a196-07807c8958f9
-- title:
--   Global Theory: length quotient smul range le finrank mul
-- statement:
--   The Global Theory construction uses the length quotient smul range le finrank mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulLeFinrankOfEmbedding.lean#L8-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulLeFinrankOfEmbedding.lean#L8-L68

import Mathlib
import Definitions.hex_cd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthLeOfForallFgSubmoduleLengthLeStatement
import Definitions.hex_a4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientScalarMulStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulLeFinrankOfEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
open GlobalTheory

theorem GlobalTheory.length_quotient_smul_range_le_finrank_mul : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K] (W M : Type) [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W] [FiniteDimensional K W] [AddCommGroup M] [Module O M] (f : M →ₗ[O] W), Function.Injective f → ∀ a : O, Module.length O (M ⧸ LinearMap.range (a • (LinearMap.id : M →ₗ[O] M))) ≤ (Module.finrank K W : ℕ∞) * Module.length O (O ⧸ Ideal.span {a}) := by sorry
