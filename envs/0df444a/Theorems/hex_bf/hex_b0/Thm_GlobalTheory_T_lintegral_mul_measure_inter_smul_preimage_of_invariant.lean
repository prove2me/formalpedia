-- Prove2me | Theorems.hex_bf.hex_b0.Thm_GlobalTheory_T_lintegral_mul_measure_inter_smul_preimage_of_invariant
-- name    : GlobalTheory.T.lintegral_mul_measure_inter_smul_preimage_of_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:31:08.499798+00:00
-- url     : https://prove2.me/theorems/bfb0d5d4-035f-4973-bb89-bd1f027a38f4
-- title:
--   T: lintegral mul measure inter smul preimage of invariant
-- statement:
--   The T construction uses the lintegral mul measure inter smul preimage of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulMeasureInterSmulPreimageOfInvariantStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulMeasureInterSmulPreimageOfInvariantStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ff.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulMeasureInterSmulPreimageOfInvariant
import Mathlib
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_95.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulMeasureInterSmulPreimageOfInvariantStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_mul_measure_inter_smul_preimage_of_invariant : ∀ (S X : Type) [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X] [MeasurableSMul₂ S X] [MeasurableInv S] (ν : Measure S) [SFinite ν] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure S X μ] (D : Set X), MeasurableSet D → ∀ (E : Set S), MeasurableSet E → ∀ (ψ : X → ℝ≥0∞), Measurable ψ → (∀ (s : S) (x : X), ψ (s • x) = ψ x) → ν E * ∫⁻ x in D, ψ x ∂μ = ∫⁻ y, ψ y * ν (E ∩ {s | s⁻¹ • y ∈ D}) ∂μ := by sorry
