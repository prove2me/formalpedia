-- Prove2me | Theorems.hex_7a.hex_9c.Thm_GlobalTheory_lintegral_mul_measure_inter_smul_preimage
-- name    : GlobalTheory.lintegral_mul_measure_inter_smul_preimage
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:25.36671+00:00
-- url     : https://prove2.me/theorems/7a9c351a-7dd6-59c9-a7c3-75f0804c11d0
-- title:
--   Global Theory: lintegral mul measure inter smul preimage
-- statement:
--   The Global Theory construction uses the lintegral mul measure inter smul preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulMeasureInterSmulPreimageOfInvariant.lean#L8-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulMeasureInterSmulPreimageOfInvariant.lean#L8-L56

import Mathlib
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_ff.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulMeasureInterSmulPreimageOfInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Pointwise
open GlobalTheory

theorem GlobalTheory.lintegral_mul_measure_inter_smul_preimage :
    ∀ (S X : Type) [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X] [MeasurableSMul₂ S X] [MeasurableInv S] (ν : Measure S) [SFinite ν] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure S X μ] (D : Set X), MeasurableSet D → ∀ (E : Set S), MeasurableSet E → ∀ (ψ : X → ℝ≥0∞), Measurable ψ → (∀ (s : S) (x : X), ψ (s • x) = ψ x) → ν E * ∫⁻ x in D, ψ x ∂μ = ∫⁻ y, ψ y * ν (E ∩ {s | s⁻¹ • y ∈ D}) ∂μ := by sorry
