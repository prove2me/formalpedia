-- Prove2me | Theorems.hex_a0.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_mem_of_forall_mul_mem_ideal_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.mem_of_forall_mul_mem_ideal_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:31:20.661823+00:00
-- url     : https://prove2.me/theorems/a08dce37-c35c-5824-9c67-dd1bec55073e
-- title:
--   Cmp: mem of forall mul mem ideal mul
-- statement:
--   The Cmp construction uses the mem of forall mul mem ideal mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemIdealSmulTopIffForallDual.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemIdealSmulTopIffForallDual.lean#L27-L38

import Mathlib
import Definitions.hex_f2.hex_07.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemIdealSmulTopIffForallDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.mem_of_forall_mul_mem_ideal_mul {O : Type*} [CommRing O] [IsDedekindDomain O]
    {𝔪 𝔞 : Ideal O} (h𝔪 : 𝔪 ≠ ⊥) {c : O} (h : ∀ m ∈ 𝔪, m * c ∈ 𝔪 * 𝔞) : c ∈ 𝔞 := by sorry
