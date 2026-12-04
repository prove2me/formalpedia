-- Prove2me | Theorems.hex_82.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_pow_eq_one_289c731ac5fd
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_pow_eq_one_289c731ac5fd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:30.891267+00:00
-- url     : https://prove2.me/theorems/823adca2-7fda-5b80-8a4e-0e2359f5f01a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists pow eq one 289c731ac5fd: P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists pow eq one 289c731ac5fd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists pow eq one 289c731ac5fd construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth exists pow eq one 289c731ac5fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L183-L189

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D}
variable {rho : Representation R D M}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_pow_eq_one_289c731ac5fd [Finite M] (rho : Representation R D M) (φ : D) :
    ∃ N : ℕ, 0 < N ∧ rho φ ^ N = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«exists_pow_eq_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_pow_eq_one_289c731ac5fd
