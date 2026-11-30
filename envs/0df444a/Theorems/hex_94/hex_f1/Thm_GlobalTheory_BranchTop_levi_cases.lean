-- Prove2me | Theorems.hex_94.hex_f1.Thm_GlobalTheory_BranchTop_levi_cases
-- name    : GlobalTheory.BranchTop.levi_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:14:33.057938+00:00
-- url     : https://prove2.me/theorems/94f1d9b2-e354-4aaf-8b63-6a978b45b2eb
-- title:
--   Branch Top: levi cases
-- statement:
--   The Branch Top construction uses the levi cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean#L82-L87

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
variable (r₀ : Fin R) (s₀ : Fin S)

theorem GlobalTheory.BranchTop.levi_cases : ∀ a b, leviP r₀ s₀ a b →
    (a = .inl r₀ ∧ b = .inl r₀) ∨ (a = .inr s₀ ∧ b = .inr s₀) ∨
    (sameBlock a b ∧ a ≠ .inl r₀ ∧ b ≠ .inl r₀ ∧ a ≠ .inr s₀ ∧ b ≠ .inr s₀) := by sorry
