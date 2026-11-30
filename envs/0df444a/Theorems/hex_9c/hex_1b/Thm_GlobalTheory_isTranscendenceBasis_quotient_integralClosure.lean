-- Prove2me | Theorems.hex_9c.hex_1b.Thm_GlobalTheory_isTranscendenceBasis_quotient_integralClosure
-- name    : GlobalTheory.isTranscendenceBasis_quotient_integralClosure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:40.210195+00:00
-- url     : https://prove2.me/theorems/9c1b92e9-6556-5b22-8604-07b671cf6960
-- title:
--   Global Theory: is Transcendence Basis quotient integral Closure
-- statement:
--   The Global Theory construction uses the is Transcendence Basis quotient integral Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTranscendenceBasisQuotientIntegralClosure.lean#L12-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTranscendenceBasisQuotientIntegralClosure.lean#L12-L77

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisQuotientIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open Polynomial

theorem GlobalTheory.isTranscendenceBasis_quotient_integralClosure
    (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K]
    [IsScalarTower k F K] (A : Subalgebra k F) (B : Subalgebra k K)
    (hB : B = (integralClosure A K).restrictScalars k) (Q : Ideal B) (hQ : Q.IsPrime) (t : A)
    (htQ : ∀ (a : A) (b : B), (b : K) = algebraMap F K a → (b ∈ Q ↔ t ∣ a))
    (m : ℕ) (y : Fin m → A)
    (hy : IsTranscendenceBasis k (fun j => Ideal.Quotient.mk (Ideal.span {t}) (y j)))
    (y' : Fin m → B) (hy' : ∀ j, (y' j : K) = algebraMap F K (y j)) :
    IsTranscendenceBasis k (fun j => Ideal.Quotient.mk Q (y' j)) := by sorry
