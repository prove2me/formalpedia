-- Prove2me | Theorems.hex_9c.hex_b5.Thm_GlobalTheory_T_step_function_indicator_span
-- name    : GlobalTheory.T.step_function_indicator_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:14:16.638486+00:00
-- url     : https://prove2.me/theorems/9cb5c818-2121-56cf-8450-3df4cd49b2b3
-- title:
--   T: step function indicator span
-- statement:
--   The T construction uses the step function indicator span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepFunctionIndicatorSpanStatement.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepFunctionIndicatorSpanStatement.lean#L11-L16

import Mathlib
import Definitions.hex_de.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepFunctionIndicatorSpan
import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_d6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepFunctionIndicatorSpanStatement
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.step_function_indicator_span : ∀ (β : Type) (le : β → β → Prop), (∀ x y z, le x y → le y z → le x z) →
    ∀ (B : Set β) (R : Finset β) (F : β → ℂ), (↑R ⊆ B) → (∀ x ∈ B, ∃ y ∈ R, le x y ∧ le y x) →
    (∀ x ∈ B, ∀ y ∈ B, le x y → le y x → F x = F y) →
    ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → β), (∀ i, a i ∈ B) ∧
      ∀ x ∈ B, F x = ∑ i, c i * (if le x (a i) then 1 else 0) := by sorry
