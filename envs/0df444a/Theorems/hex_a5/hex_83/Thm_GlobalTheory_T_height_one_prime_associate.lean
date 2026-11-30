-- Prove2me | Theorems.hex_a5.hex_83.Thm_GlobalTheory_T_height_one_prime_associate
-- name    : GlobalTheory.T.height_one_prime_associate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:25:51.575827+00:00
-- url     : https://prove2.me/theorems/a5830659-333d-525b-9158-f095f61a84e2
-- title:
--   T: height one prime associate
-- statement:
--   The T construction uses the height one prime associate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOnePrimeAssociate.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightOnePrimeAssociate.lean#L7-L12

import Mathlib
import Definitions.hex_ac.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyAssociatedAtHeightOnePrime
import Mathlib
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_37.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightOnePrimeAssociate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.height_one_prime_associate : ∀ (A' B' : Type) [CommRing A'] [CommRing B'] [IsDomain B'] [IsNoetherianRing B']
    [IsIntegrallyClosed B'] [Algebra A' B'] (𝔭 : Ideal A'), (𝔭.map (algebraMap A' B')).IsPrime →
    (𝔭.map (algebraMap A' B')).height = 1 → ∀ c : B', c ≠ 0 →
    ∃ j : A', (∃ t ∉ 𝔭.map (algebraMap A' B'), c ∣ t * algebraMap A' B' j) ∧
      (∃ t ∉ 𝔭.map (algebraMap A' B'), algebraMap A' B' j ∣ t * c) := by sorry
