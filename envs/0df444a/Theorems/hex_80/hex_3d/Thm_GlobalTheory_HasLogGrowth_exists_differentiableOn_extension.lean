-- Prove2me | Theorems.hex_80.hex_3d.Thm_GlobalTheory_HasLogGrowth_exists_differentiableOn_extension
-- name    : GlobalTheory.HasLogGrowth.exists_differentiableOn_extension
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:37:27.053599+00:00
-- url     : https://prove2.me/theorems/803d0744-f1d8-49fe-bdbe-5498648dd2f7
-- title:
--   Has Log Growth: exists differentiable On extension
-- statement:
--   The Has Log Growth construction uses the exists differentiable On extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L286-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/ContinuousNormMulOneAddAbsLogPow.lean#L286-L317

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory

theorem GlobalTheory.HasLogGrowth.exists_differentiableOn_extension {ι : Type*} [Fintype ι]
    {S : Finset ι} {U : Set (ι → ℂ)} (hU : IsOpen U) {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (U \ coordDivisor S id)) (hg : HasLogGrowth S id U f) :
    ∃ f' : (ι → ℂ) → ℂ, DifferentiableOn ℂ f' U ∧ Set.EqOn f' f (U \ coordDivisor S id) := by sorry
