-- Prove2me | Theorems.hex_b2.hex_a9.Thm_GlobalTheory_SimpleCharIndep_linearIndependent_trace
-- name    : GlobalTheory.SimpleCharIndep.linearIndependent_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:13:55.769179+00:00
-- url     : https://prove2.me/theorems/b2a9a9a4-5ac3-5267-859b-7da50bb8bed1
-- title:
--   Simple Char Indep: linear Independent trace
-- statement:
--   The Simple Char Indep construction uses the linear Independent trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentTrace.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentTrace.lean#L19-L44

import Mathlib
import Definitions.hex_90.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EndoApplyEq
import Definitions.hex_72.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.SimpleCharIndep

theorem GlobalTheory.SimpleCharIndep.linearIndependent_trace : ∀ (A : Type) [Ring A] [Algebra ℂ A] (ι : Type) [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, Module A (M i)] [∀ i, IsScalarTower ℂ A (M i)] [∀ i, Module.Finite ℂ (M i)], (∀ i, IsSimpleModule A (M i)) → (∀ i j, Nonempty (M i ≃ₗ[A] M j) → i = j) → LinearIndependent ℂ fun (i : ι) (a : A) => LinearMap.trace ℂ (M i) (Algebra.lsmul ℂ ℂ (M i) a) := by sorry
