-- Prove2me | Theorems.hex_98.hex_4e.Thm_GlobalTheory_T_eq_zero_of_sum_inc_eq_zero_of_sum_dil_eq_zero
-- name    : GlobalTheory.T.eq_zero_of_sum_inc_eq_zero_of_sum_dil_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:25:57.523478+00:00
-- url     : https://prove2.me/theorems/984ec955-7904-59bc-85a4-2a95c365b710
-- title:
--   T: eq zero of sum inc eq zero of sum dil eq zero
-- statement:
--   The T construction uses the eq zero of sum inc eq zero of sum dil eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfUpSumOfNormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfUpSumOfNormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNorm
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_sum_inc_eq_zero_of_sum_dil_eq_zero : ∀ (R V k W M : Type) [CommRing R] [AddCommGroup V] [Module R V] [Field k] [AddCommGroup W] [Module k W] [Fintype k] [DecidableEq k] [Finite W] [AddCommGroup M] [Module ℂ M] (res : R →+* k) (t : R) (Λ : Submodule R V) (π : V → W) (Φ : Pr R V k → M), Function.Surjective res → res t = 0 → (∀ x : V, t • x = 0 → x = 0) → (∀ s x, res s ≠ 0 → s • x ∈ Λ → x ∈ Λ) → Red res t Λ π → (∀ g : Module.Dual k W, g ≠ 0 → ∃ d : Pr R V k, d.L = Λ ∧ (∀ x ∈ Λ, d.f x = g (π x)) ∧ ∑ᶠ q ∈ {q | Pr.Inc res t d q}, Φ q = 0) → (∀ q : Pr R V k, q.Ok res → q.IsKer Λ → ∑ a : kˣ, Φ (q.dil (a : k)) = 0) → ∀ q : Pr R V k, q.Ok res → q.IsKer Λ → Φ q = 0 := by sorry
