-- Prove2me | Theorems.hex_7c.hex_f0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_isPrime_absNorm_eq_7d58572b7b70
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_isPrime_absNorm_eq_7d58572b7b70
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:09:26.81348+00:00
-- url     : https://prove2.me/theorems/7cf0413c-dff4-577a-8939-d586c011824a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists is Prime abs Norm eq 7d58572b7b70: P2 M Global Theory Companion Theory Hypotheses  Shintani exists is Prime abs Norm eq 7d58572b7b70
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists is Prime abs Norm eq 7d58572b7b70 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists is Prime abs Norm eq 7d58572b7b70 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoiding.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsPrimeDegreeOneAvoiding.lean#L73-L88

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_82.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_LargePrimeDivisors
import Definitions.hex_c1.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoiding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_isPrime_absNorm_eq_7d58572b7b70 {F : Type} [Field F] [NumberField F] (θ : 𝓞 F) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) (m : ℤ) (hm : (p : ℤ) ∣ (minpoly ℤ θ).eval m) :
    ∃ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime ∧ Ideal.absNorm 𝔠 = p := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_isPrime_absNorm_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_isPrime_absNorm_eq_7d58572b7b70
