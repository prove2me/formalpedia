-- Prove2me | Theorems.hex_9a.hex_0d.Thm_GlobalTheory_KZ_Tower_eval_kmap_levelRed
-- name    : GlobalTheory.KZ.Tower.eval_kmap_levelRed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:43:49.219785+00:00
-- url     : https://prove2.me/theorems/9a0d152a-5e1f-43bb-90f9-f939429ca1f2
-- title:
--   Tower: eval kmap level Red
-- statement:
--   The Tower construction uses the eval kmap level Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerPadicCompletionMapEvalDependsOnLevel.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TowerPadicCompletionMapEvalDependsOnLevel.lean#L61-L71

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ
open scoped MatrixGroups TensorProduct
open Matrix

theorem GlobalTheory.KZ.Tower.eval_kmap_levelRed : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : _root_.GlobalTheory.KZ.Tower Ω ε) (l : ℕ) [Fact l.Prime] (a : X.Khat l) (n : ℕ), ∃ M0 : ℕ, 0 < M0 ∧ ∀ φ ψ : X.K ≃+* X.K, (∀ f : X.K, (∀ γ ∈ CongruenceSubgroup.Gamma M0, X.sl (_root_.GlobalTheory.KZ.ofSL γ) f = f) → φ f = ψ f) → AdicCompletion.eval (_root_.GlobalTheory.KZ.idl l) (X.Kl l) n (X.kmap l φ a) = AdicCompletion.eval (_root_.GlobalTheory.KZ.idl l) (X.Kl l) n (X.kmap l ψ a) := by sorry
