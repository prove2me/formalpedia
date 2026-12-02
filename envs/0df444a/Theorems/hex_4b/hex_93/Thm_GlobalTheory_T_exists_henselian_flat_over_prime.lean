-- Prove2me | Theorems.hex_4b.hex_93.Thm_GlobalTheory_T_exists_henselian_flat_over_prime
-- name    : GlobalTheory.T.exists_henselian_flat_over_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:44.922155+00:00
-- url     : https://prove2.me/theorems/4b934bd2-698e-594e-ab6d-57f5217ae0c6
-- title:
--   T: exists henselian flat over prime
-- statement:
--   The T construction uses the exists henselian flat over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsHenselianFlatOverPrimeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsHenselianFlatOverPrimeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_71.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrime
import Mathlib
import Definitions.hex_a5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_henselian_flat_over_prime : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime], ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : HenselianLocalRing R') (_ : Algebra R R'), IsIntegrallyClosed R' ∧ Module.Flat R R' ∧ (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P := by sorry
