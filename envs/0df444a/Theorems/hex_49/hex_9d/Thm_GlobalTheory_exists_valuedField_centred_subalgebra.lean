-- Prove2me | Theorems.hex_49.hex_9d.Thm_GlobalTheory_exists_valuedField_centred_subalgebra
-- name    : GlobalTheory.exists_valuedField_centred_subalgebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:34:13.283346+00:00
-- url     : https://prove2.me/theorems/499d9793-cd28-55e8-aea4-f6fb6bd7a2a0
-- title:
--   Global Theory: exists valued Field centred subalgebra
-- statement:
--   The Global Theory construction uses the exists valued Field centred subalgebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValuedFieldValuationCentreLePow.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsValuedFieldValuationCentreLePow.lean#L6-L28

import Mathlib
import Definitions.hex_2a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteAlgClosedFieldCentredAtPrimeStatement
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuedFieldValuationCentreLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_valuedField_centred_subalgebra (R K : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K]
    (u : R) (hu : u ≠ 0) (A : Subalgebra R K) (hA : A.FG) (P : Ideal A) (hP : P.IsPrime)
    (huP : algebraMap R A u ∈ P) :
    ∃ (C : Type) (_ : NontriviallyNormedField C) (_ : IsUltrametricDist C) (_ : CompleteSpace C)
      (_ : IsAlgClosed C) (gam : K →+* C), (∀ x ∈ A, ‖gam x‖ ≤ 1) ∧
        ∀ x : A, x ∈ P → ‖gam (x : K)‖ < 1 := by sorry
