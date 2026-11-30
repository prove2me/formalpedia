-- Prove2me | Theorems.hex_9a.hex_18.Thm_GlobalTheory_CompanionTheory_IntegralClosureLocal_mem_maximal_iff_not_inv_mem
-- name    : GlobalTheory.CompanionTheory.IntegralClosureLocal.mem_maximal_iff_not_inv_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:25:29.916678+00:00
-- url     : https://prove2.me/theorems/9a187989-dc9d-4e36-9238-45e05ecb9a7e
-- title:
--   Integral Closure Local: mem maximal iff not inv mem
-- statement:
--   The Integral Closure Local construction uses the mem maximal iff not inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MaximalIdealMembershipOfLocal.lean#L5-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MaximalIdealMembershipOfLocal.lean#L5-L45

import Mathlib
import Definitions.hex_c8.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntegralClosureLocal

theorem GlobalTheory.CompanionTheory.IntegralClosureLocal.mem_maximal_iff_not_inv_mem {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
    (P : Ideal (integralClosure R K).toSubring) (hP : P.IsMaximal)
    (t : (integralClosure R K).toSubring) (htR : (t : K) ∈ R) :
    t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ R) := by sorry
