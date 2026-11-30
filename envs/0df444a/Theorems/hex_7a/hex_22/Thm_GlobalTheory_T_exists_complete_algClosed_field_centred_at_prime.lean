-- Prove2me | Theorems.hex_7a.hex_22.Thm_GlobalTheory_T_exists_complete_algClosed_field_centred_at_prime
-- name    : GlobalTheory.T.exists_complete_algClosed_field_centred_at_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:23:02.345217+00:00
-- url     : https://prove2.me/theorems/7a2222df-3df1-5a40-95ef-5e5bb4bb8f20
-- title:
--   T: exists complete alg Closed field centred at prime
-- statement:
--   The T construction uses the exists complete alg Closed field centred at prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCompleteAlgClosedFieldCentredAtPrimeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCompleteAlgClosedFieldCentredAtPrimeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_47.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteAlgClosedFieldCentredAtPrime
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteAlgClosedFieldCentredAtPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_complete_algClosed_field_centred_at_prime : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] (P : Ideal R), P.IsPrime → P ≠ ⊥ → ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C) (_ : IsAlgClosed C) (gam : K →+* C), (∀ r, ‖gam (algebraMap R K r)‖ ≤ 1) ∧ ∀ r ∈ P, ‖gam (algebraMap R K r)‖ < 1 := by sorry
