-- Prove2me | Theorems.hex_83.hex_9d.Thm_GlobalTheory_T_exists_highest_weight_vector_alt
-- name    : GlobalTheory.T.exists_highest_weight_vector_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:30:17.263076+00:00
-- url     : https://prove2.me/theorems/839dacb4-76f7-583f-b06f-bc4c8508ce87
-- title:
--   T: exists highest weight vector alt
-- statement:
--   The T construction uses the exists highest weight vector alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighestStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighestStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_35.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighestStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_highest_weight_vector_alt : ∀ (P Q R S : ℕ) (N : Submodule ℂ (Formalism.BasicNotions.TH.Pol P Q R S)), FiniteDimensional ℂ N → N ≠ ⊥ → (∀ (c d : Fin R), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d w ∈ N) → (∀ (c d : Fin S), ∀ w ∈ N, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d w ∈ N) → ∃ v ∈ N, v ≠ 0 ∧ (∀ c d : Fin R, c < d → GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c d v = 0) ∧ (∃ α : Fin R → ℂ, ∀ c, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.zR P Q R S) c c v = α c • v) ∧ (∀ c d : Fin S, c < d → GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) c d v = 0) ∧ (∃ β : Fin S → ℂ, ∀ d, GlobalTheory.Capelli.rowOp ℂ (GlobalTheory.LowIrr.yS P Q R S) d d v = β d • v) := by sorry
