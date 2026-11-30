-- Prove2me | Theorems.hex_da.hex_70.Thm_GlobalTheory_CompanionTheory_Domination_eq_ofPrime
-- name    : GlobalTheory.CompanionTheory.Domination.eq_ofPrime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:16.570298+00:00
-- url     : https://prove2.me/theorems/da709b3b-786f-499d-8627-01c24d6d0b6b
-- title:
--   Domination: eq of Prime
-- statement:
--   The Domination construction uses the eq of Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMax.lean#L26-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMax.lean#L26-L58

import Mathlib
import Definitions.hex_bf.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Domination

theorem GlobalTheory.CompanionTheory.Domination.eq_ofPrime {K : Type} [Field K] (T D : Subring K) (P : Ideal T) [P.IsPrime]
    (hP : ∀ t : T, t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ D)) (hTD : T ≤ D)
    (gen : ∀ a ∈ D, ∃ u ∈ T, ∃ v ∈ T, v ≠ 0 ∧ v⁻¹ ∈ D ∧ a = u / v) :
    D = (LocalSubring.ofPrime T P).toSubring := by sorry
