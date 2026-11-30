-- Prove2me | Theorems.hex_bb.hex_21.Thm_GlobalTheory_IwConst_measurePreserving_of_sum_sq_eq
-- name    : GlobalTheory.IwConst.measurePreserving_of_sum_sq_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:04.311932+00:00
-- url     : https://prove2.me/theorems/bb215a9f-0d7a-5716-9486-97da6cbe5b19
-- title:
--   Iw Const: measure Preserving of sum sq eq
-- statement:
--   The Iw Const construction uses the measure Preserving of sum sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfSumSqEq.lean#L7-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfSumSqEq.lean#L7-L29

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_00.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfSumSqEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst

theorem GlobalTheory.IwConst.measurePreserving_of_sum_sq_eq : ∀ (k a b : ℕ), k = a + b → ∀ Q : (Fin k → ℝ) →ₗ[ℝ] (Fin a → ℝ) × (Fin b → ℝ), (∀ z, ∑ i, (Q z).1 i ^ 2 + ∑ i, (Q z).2 i ^ 2 = ∑ i, z i ^ 2) → MeasurePreserving Q volume volume := by sorry
