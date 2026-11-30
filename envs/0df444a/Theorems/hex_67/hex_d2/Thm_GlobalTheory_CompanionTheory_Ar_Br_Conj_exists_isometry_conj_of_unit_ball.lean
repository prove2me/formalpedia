-- Prove2me | Theorems.hex_67.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Br_Conj_exists_isometry_conj_of_unit_ball
-- name    : GlobalTheory.CompanionTheory.Ar.Br.Conj.exists_isometry_conj_of_unit_ball
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:55:04.696315+00:00
-- url     : https://prove2.me/theorems/67d25e3c-ee85-407d-be20-d1a030c3d9c1
-- title:
--   Conj: exists isometry conj of unit ball
-- statement:
--   The Conj construction uses the exists isometry conj of unit ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicEmbeddingsConjugateOfUnits.lean#L150-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicEmbeddingsConjugateOfUnits.lean#L150-L185

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_09.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingsConjugateOfUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Conj
open UniformSpace Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.CompanionTheory.Ar.Br.Conj.exists_isometry_conj_of_unit_ball (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (κ κ' : K →+* ℂ_[p]) (h : ∀ a : K, ‖κ a‖ ≤ 1 ↔ ‖κ' a‖ ≤ 1) :
    ∃ g : ℂ_[p] ≃+* ℂ_[p], (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ a, g (κ a) = κ' a := by sorry
