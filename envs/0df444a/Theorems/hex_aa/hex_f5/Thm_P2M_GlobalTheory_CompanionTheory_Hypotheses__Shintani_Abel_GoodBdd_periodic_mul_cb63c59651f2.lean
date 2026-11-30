-- Prove2me | Theorems.hex_aa.hex_f5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_periodic_mul_cb63c59651f2
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_periodic_mul_cb63c59651f2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:31.882232+00:00
-- url     : https://prove2.me/theorems/aaf54c36-82f2-550e-ba05-8c9ee1299e16
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd periodic mul cb63c59651f2: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd periodic mul cb63c59651f2
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd periodic mul cb63c59651f2 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd periodic mul cb63c59651f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PeriodicWeightBounded.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PeriodicWeightBounded.lean#L9-L14

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_5e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.GoodBdd

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_periodic_mul_cb63c59651f2 {r l : ℕ} {v : (Fin r → ℕ) → ℚ}
    (hv : ∀ i, ∀ m, v (m + (Pi.single i l : Fin r → ℕ)) = v m) (i : Fin r) (k : ℕ)
    (m : Fin r → ℕ) : v (m + (Pi.single i (k * l) : Fin r → ℕ)) = v m := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«GoodBdd».«periodic_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_periodic_mul_cb63c59651f2
