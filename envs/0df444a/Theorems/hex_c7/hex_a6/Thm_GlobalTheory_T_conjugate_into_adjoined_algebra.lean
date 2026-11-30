-- Prove2me | Theorems.hex_c7.hex_a6.Thm_GlobalTheory_T_conjugate_into_adjoined_algebra
-- name    : GlobalTheory.T.conjugate_into_adjoined_algebra
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:19:42.897146+00:00
-- url     : https://prove2.me/theorems/c7a64919-77ff-545e-8ce4-32efbad40c98
-- title:
--   T: conjugate into adjoined algebra
-- statement:
--   The T construction uses the conjugate into adjoined algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateIntoAdjoinedAlgebra.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateIntoAdjoinedAlgebra.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRingLocalizationMembership
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateIntoAdjoinedAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.conjugate_into_adjoined_algebra : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (δ : GL (Fin n) F') (γ : GL (Fin n) F), IsNorm s δ γ → ∃ y : GL (Fin n) F', ((y⁻¹ * δ * galAct F F' n s y : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ Algebra.adjoin F' {((incl F F' n γ : GL (Fin n) F') : Matrix (Fin n) (Fin n) F')} ∧ nrm s (y⁻¹ * δ * galAct F F' n s y) = incl F F' n γ := by sorry
