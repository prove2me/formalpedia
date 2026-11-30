-- Prove2me | Theorems.hex_be.hex_37.Thm_GlobalTheory_T_regular_topForm_pole_order_height_one_prime
-- name    : GlobalTheory.T.regular_topForm_pole_order_height_one_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:03:58.970175+00:00
-- url     : https://prove2.me/theorems/be374a09-fac8-5d14-8c83-5bcc2b3bf12b
-- title:
--   T: regular top Form pole order height one prime
-- statement:
--   The T construction uses the regular top Form pole order height one prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularTopFormPoleOrderHeightOnePrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularTopFormPoleOrderHeightOnePrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_31.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTopFormPoleOrderHeightOnePrime
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_8d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTopFormPoleOrderHeightOnePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regular_topForm_pole_order_height_one_prime : ∀ (k F K : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] [FiniteDimensional F K] (d : ℕ) (u : Fin d → F), AlgebraicIndependent k u → ∀ (A : Subalgebra k F) [IsFractionRing A F], A = Algebra.adjoin k (Set.range u) → ∀ (B : Subalgebra k K), B = (integralClosure A K).restrictScalars k → Algebra.Smooth k B → ∀ τ : DR k K →ₗ[K] K, τ (ExteriorAlgebra.ιMulti K d fun j => D k K (algebraMap F K (u j))) = 1 → ∀ (Q : Ideal B), Q.IsPrime → Q.height = 1 → ∀ (t : A) (s : B) (e : ℕ), Irreducible t → 1 ≤ e → s ∈ Q → (∀ y ∈ Q, ∃ c r : B, r ∉ Q ∧ r * y = c * s) → (∃ a r : B, a ∉ Q ∧ r ∉ Q ∧ (r : K) * algebraMap F K t = a * s ^ e) → ∀ z : K, (∃ r : B, r ∉ Q ∧ ∃ y ∈ omB k K B d, τ y = r * z) ↔ ∃ c r : B, r ∉ Q ∧ (r : K) * s ^ (e - 1) * z = c := by sorry
