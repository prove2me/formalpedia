-- Prove2me | Theorems.hex_c5.hex_34.Thm_GlobalTheory_CompanionTheory_CommAlg_exists_flat_henselian_normal_over_prime
-- name    : GlobalTheory.CompanionTheory.CommAlg.exists_flat_henselian_normal_over_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:58.533174+00:00
-- url     : https://prove2.me/theorems/c534b5d5-1d01-5ca7-8df5-7238e8ee57de
-- title:
--   Comm Alg: exists flat henselian normal over prime
-- statement:
--   The Comm Alg construction uses the exists flat henselian normal over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsHenselianFlatOverPrime.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsHenselianFlatOverPrime.lean#L6-L11

import Mathlib
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_71.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg

theorem GlobalTheory.CompanionTheory.CommAlg.exists_flat_henselian_normal_over_prime :
    ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (P : Ideal R) [P.IsPrime],
      ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : HenselianLocalRing R')
        (_ : Algebra R R'), IsIntegrallyClosed R' ∧ Module.Flat R R' ∧
          (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P := by sorry
