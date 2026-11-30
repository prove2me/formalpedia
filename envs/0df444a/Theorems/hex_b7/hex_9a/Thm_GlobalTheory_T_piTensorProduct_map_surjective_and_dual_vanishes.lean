-- Prove2me | Theorems.hex_b7.hex_9a.Thm_GlobalTheory_T_piTensorProduct_map_surjective_and_dual_vanishes
-- name    : GlobalTheory.T.piTensorProduct_map_surjective_and_dual_vanishes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:46:49.888593+00:00
-- url     : https://prove2.me/theorems/b79a7570-2fe2-5a85-be8d-8702441f03b0
-- title:
--   T: pi Tensor Product map surjective and dual vanishes
-- statement:
--   The T construction uses the pi Tensor Product map surjective and dual vanishes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorMapSurjectiveAndKerStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PiTensorMapSurjectiveAndKerStatement.lean#L7-L8

import Mathlib
import Definitions.hex_73.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKer
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_10.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.piTensorProduct_map_surjective_and_dual_vanishes : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : ι → Type) [∀ τ, AddCommGroup (A τ)] [∀ τ, Module ℂ (A τ)] [∀ τ, AddCommGroup (B τ)] [∀ τ, Module ℂ (B τ)] (π : ∀ τ, A τ →ₗ[ℂ] B τ), (∀ τ, Function.Surjective (π τ)) → Function.Surjective (PiTensorProduct.map π) ∧ ∀ l : Module.Dual ℂ (⨂[ℂ] τ, A τ), (∀ (τ : ι) (x : ∀ σ, A σ), π τ (x τ) = 0 → l (PiTensorProduct.tprod ℂ x) = 0) → ∀ z, PiTensorProduct.map π z = 0 → l z = 0 := by sorry
