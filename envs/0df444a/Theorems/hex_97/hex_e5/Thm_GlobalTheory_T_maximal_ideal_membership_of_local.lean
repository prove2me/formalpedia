-- Prove2me | Theorems.hex_97.hex_e5.Thm_GlobalTheory_T_maximal_ideal_membership_of_local
-- name    : GlobalTheory.T.maximal_ideal_membership_of_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:49.335807+00:00
-- url     : https://prove2.me/theorems/97e5f9ca-2588-42e9-9f3b-822a1a01260c
-- title:
--   T: maximal ideal membership of local
-- statement:
--   The T construction uses the maximal ideal membership of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MaximalIdealMembershipOfLocalStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MaximalIdealMembershipOfLocalStatement.lean#L5-L6

import Mathlib
import Definitions.hex_c8.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocal
import Mathlib
import Definitions.hex_96.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MaximalIdealMembershipOfLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.maximal_ideal_membership_of_local : ∀ {K : Type} [Field K] (R : Subring K) [IsLocalRing R] (P : Ideal (integralClosure R K).toSubring), P.IsMaximal → ∀ (t : (integralClosure R K).toSubring), (t : K) ∈ R → (t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ R)) := by sorry
