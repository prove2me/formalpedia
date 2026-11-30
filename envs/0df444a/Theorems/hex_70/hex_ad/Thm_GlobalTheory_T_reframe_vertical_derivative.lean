-- Prove2me | Theorems.hex_70.hex_ad.Thm_GlobalTheory_T_reframe_vertical_derivative
-- name    : GlobalTheory.T.reframe_vertical_derivative
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:33:49.597352+00:00
-- url     : https://prove2.me/theorems/70addc87-8078-50b0-b45b-c4e3762ffa62
-- title:
--   T: reframe vertical derivative
-- statement:
--   The T construction uses the reframe vertical derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReframeVerticalDerivativeStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReframeVerticalDerivativeStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reframe_vertical_derivative : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g), IsPeriodMap B τ → IsPeriodMap B (fun b => moeb γ (τ b)) → ∀ P ∈ cov B g, DifferentiableAt ℂ (reframe τ γ) P ∧ ∀ a : Fin g, fderiv ℝ (reframe τ γ) P (vert E a) = ∑ c, (den γ (τ P.1))⁻¹ a c • vert E c := by sorry
